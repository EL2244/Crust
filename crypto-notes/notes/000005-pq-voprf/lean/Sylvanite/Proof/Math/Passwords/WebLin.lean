import Sylvanite.Proof.Math.Passwords.LinHarden
import Sylvanite.Proof.Math.Passwords.Ind
import Sylvanite.Spec.Passwords.Web
import Sylvanite.Spec.Passwords.Ind
/-!
Lemmas for showing that web server steps use each session once and call no server's key: steps that only use the desk,
renaming, single use, and calls without a key.
-/
namespace Sylvanite.Pw.Web
open Final Harden Ind
variable {K S St SK K' St' SK' α β γ δ : Type} {F : Maps K St SK K' St' SK'} (shape : Bytes → Option Shape)

/-- Steps that only use the desk. -/
def Deskly (x : ∀ K St SK, Act K St SK α) : Prop := ∃ g : Desk → Except Why α × Desk, ∀ K St SK d, (x K St SK).run d = pure (g d)

theorem act_bind (x : Act K St SK α) (f : α → Act K St SK β) (d) : (x >>= f).run d = x.run d >>= fun o =>
    match o.1 with | .ok a => (f a).run o.2 | .error e => pure (.error e, o.2) := by
  refine congrArg _ (funext ?_); rintro ⟨_ | _, _⟩ <;> rfl
theorem act_lift (x : Act K St SK α) (d) : (ExceptT.lift x.run : Act K St SK _).run d =
    (fun o => (.ok o.1, o.2)) <$> x.run d := rfl

namespace Deskly
theorem bind {x : ∀ K St SK, Act K St SK α} {f : α → ∀ K St SK, Act K St SK β} (h : Deskly x) (hf : ∀ a, Deskly (f a)) :
    Deskly fun K St SK => x K St SK >>= (f · K St SK) := by
  obtain ⟨g, h⟩ := h
  choose k hf using hf
  refine ⟨fun d => match (g d).1 with | .ok a => k a (g d).2 | .error e => (.error e, (g d).2), fun _ _ _ d => ?_⟩
  rw [act_bind, h, pure_bind]; split <;> simp_all
theorem lift {x : ∀ K St SK, Act K St SK α} (h : Deskly x) : Deskly fun K St SK => ExceptT.lift (x K St SK).run := by
  obtain ⟨g, h⟩ := h
  exact ⟨fun d => (.ok (g d).1, (g d).2), fun _ _ _ d => by rw [act_lift, h]; rfl⟩
theorem mk (r : Except Why α) : Deskly fun _ _ _ => ExceptT.mk (pure r) := ⟨fun d => (r, d), fun _ _ _ _ => rfl⟩
theorem pure' (a : α) : Deskly fun _ _ _ => pure a := mk (.ok a)
theorem fail' (e) : Deskly fun _ _ _ => (fail e : Act _ _ _ α) := mk (.error _)
theorem read' : Deskly fun _ _ _ => read := ⟨_, fun _ _ _ _ => rfl⟩
theorem write' (x) : Deskly fun _ _ _ => write x := ⟨_, fun _ _ _ _ => rfl⟩
theorem charged' (x) : Deskly fun _ _ _ => charged x := ⟨_, fun _ _ _ _ => rfl⟩
theorem get' : Deskly fun _ _ _ => get := ⟨fun d => (.ok d, d), fun _ _ _ _ => rfl⟩
theorem lookup' (a) : Deskly fun _ _ _ => lookup a := ⟨_, fun _ _ _ _ => rfl⟩
theorem swap' (a o n) : Deskly fun _ _ _ => swap a o n := ⟨_, fun _ _ _ _ => rfl⟩
theorem ready' : Deskly fun _ _ _ => ready :=
  read'.bind fun _ => (charged' _).bind fun r => (write' _).bind fun _ => by cases r; exacts [fail' _, pure' _]
end Deskly

def reserved : Act K St SK Unit := do
  let old ← read
  match ← charged old with
  | .error e => write old; fail e
  | .ok new => write new.1
def settled (r : Except Why α) : Act K St SK α := do
  if r matches .error (some .badServer) then pure () else
    discard (ExceptT.lift (do write ((← read) - (← get).rate.every) : Act K St SK Unit).run)
  ExceptT.mk (pure r)

theorem still_reserved : Deskly fun _ _ _ => reserved :=
  Deskly.read'.bind fun _ => (Deskly.charged' _).bind fun r => by
    cases r; exacts [(Deskly.write' _).bind fun _ => .fail' _, .write' _]
theorem still_settled (r : Except Why α) : Deskly fun _ _ _ => settled r := by
  have := (Deskly.read'.bind fun x => Deskly.get'.bind fun d => Deskly.write' (x - d.rate.every)).lift.bind fun _ => Deskly.mk r
  have e {K St SK β} (x : Act K St SK β) (y : Act K St SK α) : (discard x >>= fun _ => y) = x >>= fun _ => y := bind_map_left ..
  unfold settled
  rcases r with (_ | (_|_|_|_|_|_|_|_)) | _ <;> first | exact .mk _ | (simp only [Bool.false_eq_true, if_false, e]; exact this)

theorem guarded_split (p : Party K St SK α) : guarded p = reserved >>= fun _ => ExceptT.lift (party p).run >>= settled := by
  unfold guarded reserved
  simp only [bind_assoc]
  refine bind_congr fun _ => bind_congr fun r => ?_
  cases r
  · simp only [bind_assoc]; rfl
  · rfl

/-! ### Renaming -/

def NatA (F : Maps K St SK K' St' SK') (m : α → β) (x : Act K St SK α) (x' : Act K' St' SK' β) : Prop :=
  ∀ d, Nat' F (Prod.map (Except.map m) id) (x.run d) (x'.run d)

theorem nat_faulty {m : α → β} {c c'} (h : Nat' F m c c') (f) :
    Nat' F (Prod.map (Option.map m) id) (faulty c f) (faulty c' f) := by
  induction c generalizing c' f with
  | pure a => cases h; rfl
  | sample p k ih => obtain ⟨k', rfl, h⟩ := h; exact ⟨_, rfl, fun r => ih r (h r) f⟩
  | query q k ih =>
    obtain ⟨k', rfl, h⟩ := h
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _
    case rand => exact .ite (fun _ => rfl) fun _ => ⟨_, rfl, fun r => ih r (h r) _⟩
    case hard => exact .ite (fun _ => rfl) fun _ => ⟨_, rfl, fun r => ih r (h r) _⟩
    all_goals exact ⟨_, rfl, fun r => ih _ (h _) _⟩

namespace NatA
theorem still {x : ∀ K St SK, Act K St SK α} (h : Deskly x) : NatA F id (x K St SK) (x K' St' SK') := fun d => by
  obtain ⟨g, h⟩ := h
  rw [h, h]; refine .pure' ?_; rcases g d with ⟨_ | _, _⟩ <;> rfl
theorem pure' {m : α → β} {a b} (h : b = m a) : NatA F m (pure a) (pure b) := fun _ => .pure' (h ▸ rfl)
theorem throw' {m : α → β} (e) : NatA F m (throw e) (throw e) := fun _ => .pure' rfl
theorem bind {m : α → β} {n : γ → δ} {c c' f f'} (h : NatA F m c c') (hf : ∀ a, NatA F n (f a) (f' (m a))) :
    NatA F n (c >>= f) (c' >>= f') := fun d => by
  rw [act_bind, act_bind]
  refine (h d).bind ?_
  rintro ⟨_ | a, d⟩
  exacts [.pure' rfl, hf a d]
theorem sbind {x : ∀ K St SK, Act K St SK α} (h : Deskly x) {n : γ → δ} {f f'} (hf : ∀ a, NatA F n (f a) (f' a)) :
    NatA F n (x K St SK >>= f) (x K' St' SK' >>= f') := (still h).bind hf
theorem map {m : α → β} {n : γ → δ} {c c'} {f : α → γ} {f' : β → δ} (h : NatA F m c c')
    (hf : ∀ a, f' (m a) = n (f a)) : NatA F n (f <$> c) (f' <$> c') := by
  simp only [map_eq_pure_bind]; exact h.bind fun a => pure' (hf a)
theorem ite {m : α → β} {p : Prop} [Decidable p] {a b a' b'} (h : NatA F m a a') (h' : NatA F m b b') :
    NatA F m (if p then a else b) (if p then a' else b') := by split_ifs; exacts [h, h']
theorem party {m : α → β} {c c'} (h : NatP F m c c') : NatA F m (party c) (party c') := fun d =>
  (nat_faulty h d.faults).map (by rintro ⟨_ | _ | _, _⟩ <;> rfl)
theorem guarded {c c'} (h : NatP F (id : α → α) c c') : NatA F id (guarded c) (guarded c') := by
  rw [guarded_split, guarded_split]
  refine sbind still_reserved fun _ => bind (m := id) (fun d => ?_) fun r => still (still_settled r)
  rw [act_lift, act_lift]
  exact (party h d).map (by rintro ⟨_ | _, _⟩ <;> rfl)
end NatA

/-! ### Single use -/

theorem Ok.mono' {Q Q' : α → Sts S → Prop} {c : Hon K (S × ℕ) SK α} {t} (h : Ok Q c t) (e : ∀ a t, Q a t → Q' a t) :
    Ok Q' c t := by simpa using h.bind (f := pure) e

/-- From a state in which session `j` is closed, `Ok` cannot promise that it ends otherwise. -/
theorem stays_closed {c : Hon K (S × ℕ) SK α} {t : Sts S} {j : ℕ} (e : t[j]? = some none) :
    ¬ Ok (fun _ t' => t'[j]? ≠ some none) c t := fun h => by
  induction c generalizing t with
  | pure a => exact h e
  | sample p k ih => exact ih _ e (h p.support_nonempty.some)
  | query q k ih =>
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | ⟨st, _⟩
    case oprf.gen => exact h
    case oprf.validate => exact h
    case oprf.blind =>
      exact ih _ (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]) (h none)
    case oprf.finalize =>
      refine ih _ ?_ (h.2 none)
      rw [List.getElem?_set]; split_ifs with a b
      · rfl
      · exact absurd (a ▸ (List.getElem?_eq_some_iff.1 e).1) b
      · exact e
    all_goals exact ih _ e (h default)

theorem Ok.all {ι} [Nonempty ι] {Q : ι → α → Sts S → Prop} {c : Hon K (S × ℕ) SK α} {t} (h : ∀ i, Ok (Q i) c t) :
    Ok (fun a t => ∀ i, Q i a t) c t := by
  have i₀ := Classical.arbitrary ι
  induction c generalizing t with
  | pure a => exact h
  | sample p k ih => exact fun r => ih r fun i => h i r
  | query q k ih =>
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _
    case oprf.gen => exact h i₀
    case oprf.validate => exact h i₀
    case oprf.finalize => exact ⟨(h i₀).1, fun y => ih _ fun i => (h i).2 y⟩
    all_goals exact fun r => ih _ fun i => h i r

theorem tr_faulty {pre} {c : Hon K (S × ℕ) SK α} {post} (h : Tr pre c post) (f) :
    Tr pre (faulty c f) fun o => o.1.elim [] post := by
  refine ⟨fun t fr o => ?_⟩
  have := h.out t fr o
  replace o : Own t fr := o.sub (List.sublist_append_right ..).subperm
  clear h
  induction c generalizing t f with
  | pure a => exact this
  | sample p k ih => exact fun r => ih r f t (this r) o
  | query q k ih =>
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | ⟨st, _⟩
    case oprf.gen => exact this
    case oprf.validate => exact this
    case oprf.blind => exact fun r => ih _ _ _ (this r) (o.add _)
    case oprf.finalize =>
      refine ⟨this.1, fun y => ih _ _ _ (this.2 y) ⟨o.1, fun x hx => ?_⟩⟩
      rw [List.getElem?_set_ne, o.2 x hx]
      intro e
      refine stays_closed (j := x.2) ?_ (Ok.mono' (this.2 y) fun a t' o' => by simp [o'.2 x (List.mem_append_right _ hx)])
      rw [← e, List.getElem?_set_self (List.getElem?_eq_some_iff.1 this.1).1]
    case rand => simp only [faulty]; split; exacts [o, fun r => ih _ _ _ (this r) o]
    case hard => simp only [faulty]; split; exacts [o, fun r => ih _ _ _ (this r) o]
    all_goals exact fun r => ih _ _ _ (this r) o

def TrA (pre : List (S × ℕ)) (x : Act K (S × ℕ) SK α) (post : α → List (S × ℕ)) : Prop :=
  ∀ d, Tr pre (x.run d) fun o => o.1.toOption.elim [] post

namespace TrA
theorem pure' {pre} {a : α} {post : α → List (S × ℕ)} (h : (post a).Subperm pre) :
    TrA (K := K) (SK := SK) pre (pure a) post := fun _ => .pure' h
theorem throw' {pre} (e) {post : α → List (S × ℕ)} : TrA (K := K) (SK := SK) pre (throw e) post :=
  fun _ => .pure' List.nil_subperm
/-- The first part uses the sessions, and the second those that it returns. -/
theorem bind {pre mid} {c : Act K (S × ℕ) SK α} {f : α → Act K (S × ℕ) SK β} {post} (h : TrA pre c mid)
    (hf : ∀ a, TrA (mid a) (f a) post) : TrA pre (c >>= f) post := fun d => by
  rw [act_bind]
  refine .bind [] (h d) (by simp [List.Subperm.refl]) ?_
  rintro ⟨_ | a, d⟩
  exacts [.pure' List.nil_subperm, by simpa [Except.toOption] using hf a d]
theorem sbind {x : ∀ K St SK, Act K St SK α} (h : Deskly x) {pre} {f : α → Act K (S × ℕ) SK β} {post}
    (hf : ∀ a, TrA pre (f a) post) : TrA pre (x _ _ _ >>= f) post := fun d => by
  obtain ⟨g, h⟩ := h
  rw [act_bind, h, pure_bind]
  split
  exacts [hf _ _, .pure' List.nil_subperm]
theorem still {x : ∀ K St SK, Act K St SK α} (h : Deskly x) : TrA [] (x K (S × ℕ) SK) fun _ => [] := by
  simpa using sbind h (f := pure) fun _ => pure' (.refl _)
theorem map {pre mid} {c : Act K (S × ℕ) SK α} {f : α → β} {post} (h : TrA pre c mid) (e : ∀ a, post (f a) = mid a) :
    TrA pre (f <$> c) post := by
  rw [map_eq_pure_bind]; exact h.bind fun a => pure' (e a ▸ .refl _)
theorem ite {pre} {p : Prop} [Decidable p] {a b : Act K (S × ℕ) SK α} {post} (h : TrA pre a post) (h' : TrA pre b post) :
    TrA pre (if p then a else b) post := by split_ifs; exacts [h, h']
theorem party {pre} {c : Party K (S × ℕ) SK α} {post} (h : TrP pre c post) : TrA pre (party c) post := fun d =>
  .map [] (tr_faulty h d.faults) (by simp [List.Subperm.refl]) (by
    rintro ⟨_ | _ | _, _⟩ <;> first | exact List.nil_subperm | exact (List.append_nil _).symm ▸ .refl _)
theorem guarded {pre} {c : Party K (S × ℕ) SK α} (h : TrP pre c fun _ => []) : TrA pre (guarded c) fun _ => [] := by
  rw [guarded_split]
  refine sbind still_reserved fun _ => bind (mid := fun _ => []) (fun d => ?_) fun r => still (still_settled r)
  rw [act_lift]
  exact .map [] (party h d) (by simp [List.Subperm.refl]) fun _ => List.nil_subperm
end TrA


/-! ### No call of a server's key -/

section
variable {p : Hon ℕ ℕ ℕ α}
theorem cl_bind {f : α → Hon ℕ ℕ ℕ β} (h : p.Client) (hf : ∀ a, (f a).Client) : (p >>= f).Client :=
  Comp.Cost.bind h hf
theorem cl_pure (a : α) : (pure a : Hon ℕ ℕ ℕ α).Client := .pure ..
theorem cl_ask {q : Call ℕ ℕ ℕ} (h : q.keyed = 0) : Hon.Client (Comp.ask (R := Call.Ans) q) :=
  (Comp.Cost.ask q).mono h.le

def ClP (p : Party ℕ ℕ ℕ α) : Prop := Hon.Client p.run
namespace ClP
theorem bind {p : Party ℕ ℕ ℕ α} {f : α → Party ℕ ℕ ℕ β} (h : ClP p) (hf : ∀ a, ClP (f a)) : ClP (p >>= f) :=
  cl_bind h fun a => by cases a; exacts [cl_pure _, hf _]
theorem pure' (a : α) : ClP (pure a) := cl_pure _
theorem lift (x : Except Err α) : ClP (Pw.lift x) := cl_pure _
theorem need (e) (o : Option α) : ClP (need e o) := by cases o <;> exact cl_pure _
theorem check (e b) : ClP (check e b) := by cases b <;> exact cl_pure _
theorem call {q} (h : q.keyed = 0) : ClP (call q) := cl_bind (cl_ask h) fun _ => cl_pure _
theorem map {p : Party ℕ ℕ ℕ α} {f : α → β} (h : ClP p) : ClP (f <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ => pure' _
theorem mapM {ι} {f : ι → Party ℕ ℕ ℕ α} (l : List ι) (h : ∀ i, ClP (f i)) : ClP (l.mapM f) := by
  induction l with
  | nil => exact pure' _
  | cons i l ih => rw [List.mapM_cons]; exact (h i).bind fun _ => ih.bind fun _ => pure' _
theorem hash (n l f) : ClP (hash n l f) := (call rfl).map
theorem mask (l f d) : ClP (mask l f d) := (mapM _ fun _ => hash ..).bind fun _ => pure' _
theorem finalize (ps b) : ClP (finalize ps b) := by
  induction ps generalizing b with
  | nil => exact pure' _
  | cons p ps ih => exact (check ..).bind fun _ => (call rfl).bind fun _ => (need ..).bind fun _ => (ih _).bind fun _ => pure' _
theorem rw (w : Waiting ℕ) (r) : ClP (w.rw r) :=
  bind ((finalize ..).bind fun _ => (need ..).bind fun _ => (check ..).bind fun _ => pure' _) fun _ =>
    (hash ..).bind fun _ => (call rfl).bind fun _ => hash ..
theorem start (w a x r n) : ClP (start shape w a x r n) :=
  (need ..).bind fun _ => (lift _).bind fun _ => (lift _).bind fun _ => bind (mapM _ fun _ =>
    (need ..).bind fun _ => (call rfl).bind fun _ => (need ..).bind fun _ => (check ..).bind fun _ => pure' _) fun _ => pure' _
theorem enrolment (k) : ClP (enrolment shape k) := (need ..).bind fun _ => pure' _
theorem enrol (w a pw k) : ClP (enrol shape w a pw k) :=
  bind (by cases k; exacts [call rfl, pure' _]) fun _ => (call rfl).bind fun _ => (enrolment ..).bind fun _ =>
    (hash ..).bind fun _ => (start ..).bind fun _ => pure' _
theorem rekey (w o) : ClP (rekey shape w o) :=
  (enrolment ..).bind fun _ => (need ..).bind fun _ => (start ..).bind fun _ => pure' _
theorem verify (w a pw r) : ClP (verify shape w a pw r) :=
  (hash ..).bind fun _ => bind (by cases r; exacts [pure' _, lift _]) fun _ => (hash ..).bind fun _ =>
    (start ..).bind fun _ => pure' _
theorem enrolled (w s r) : ClP (enrolled w s r) :=
  (rw ..).bind fun _ => bind ((call rfl).bind fun _ => (mask ..).bind fun _ => (hash ..).bind fun _ => pure' _) fun _ => lift _
theorem verified (w s r) : ClP (verified w s r) :=
  (rw ..).bind fun _ => bind ((check ..).bind fun _ => (hash ..).bind fun _ => (check ..).bind fun _ => mask ..) fun _ => pure' _
end ClP

theorem cl_faulty (h : p.Client) (f) : (faulty p f).Client := by
  induction p generalizing f with
  | pure a => exact cl_pure _
  | sample p k ih => cases h with | sample _ _ _ h => exact .sample _ _ _ fun r => ih r (h r) f
  | query q k ih =>
    obtain ⟨z, h⟩ : q.keyed = 0 ∧ ∀ r, Hon.Client (k r) := by
      unfold Hon.Client at h ⊢
      generalize e : 0 = n at h
      cases h with | query _ _ m h => exact ⟨by omega, by rwa [show Call.keyed q + m = m by omega]⟩
    have this (f) : Hon.Client (.query q fun r => faulty (k r) f) := cl_bind (cl_ask z) fun r => ih r (h r) f
    rcases q with _ | _ | _ | _
    case rand => simp only [faulty]; split; exacts [cl_pure _, this _]
    case hard => simp only [faulty]; split; exacts [cl_pure _, this _]
    all_goals exact this _

def ClA (x : Act ℕ ℕ ℕ α) : Prop := ∀ d, Hon.Client (x.run d)
namespace ClA
theorem still {x : ∀ K St SK, Act K St SK α} (h : Deskly x) : ClA (x ℕ ℕ ℕ) := fun d => by
  obtain ⟨g, h⟩ := h; rw [h]; exact cl_pure _
theorem bind {x : Act ℕ ℕ ℕ α} {f : α → Act ℕ ℕ ℕ β} (h : ClA x) (hf : ∀ a, ClA (f a)) : ClA (x >>= f) := fun d => by
  rw [act_bind]; refine cl_bind (h d) ?_; rintro ⟨_ | a, d⟩; exacts [cl_pure _, hf a d]
theorem ite {c : Prop} [Decidable c] {a b : Act ℕ ℕ ℕ α} (h : ClA a) (h' : ClA b) : ClA (if c then a else b) := by
  split_ifs; exacts [h, h']
theorem sent {x : Party ℕ ℕ ℕ α} {f : α → β} (h : ClP x) : ClA (f <$> party x) := by
  rw [map_eq_pure_bind]
  exact bind (fun _ => cl_bind (cl_faulty h _) fun _ => cl_pure _) fun _ _ => cl_pure _
theorem guarded {x : Party ℕ ℕ ℕ α} (h : ClP x) : ClA (guarded x) := by
  rw [guarded_split]
  exact (still still_reserved).bind fun _ => bind (fun _ => cl_bind (cl_bind (cl_faulty h _) fun _ => cl_pure _)
    fun _ => cl_pure _) fun r => still (still_settled r)
end ClA
end

end Sylvanite.Pw.Web
