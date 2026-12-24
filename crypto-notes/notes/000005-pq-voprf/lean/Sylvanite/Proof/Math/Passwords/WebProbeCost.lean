import Sylvanite.Proof.Math.Passwords.WebProbeDefs
import Sylvanite.Proof.Math.Passwords.WebLin
import Sylvanite.Proof.Math.Passwords.HardenRogueBind
/-! The cost of the web server's steps, and `probing` is linear. -/
namespace Sylvanite.Pw.Probe
open Final Final.Model Harden Web Account
open Sylvanite.Comp hiding pure
variable {K St SK α β : Type} {a : Price} {n m : ℕ} (shape : Bytes → Option Shape)

theorem sp_faulty {P : α → Prop} {c : Hon K St SK α} (h : Sp a P c n) (f) :
    Sp a (fun o => ∀ x ∈ o.1, P x) (faulty c f) n := by
  induction c generalizing n f with
  | pure x => exact fun _ e => by cases e; exact h
  | sample p k ih => exact fun b e => ih b (h b e) f
  | query q k ih =>
    have go f : Sp a (fun o => ∀ x ∈ o.1, P x) (.query q fun r => faulty (k r) f) n := ⟨h.1, fun r e => ih r (h.2 r e) f⟩
    rcases q with _ | _ | _ | _
    · exact go f
    · unfold faulty; dsimp only; split; exacts [nofun, go _]
    · unfold faulty; dsimp only; split; exacts [nofun, go _]
    · exact go f

def Toll (a : Price) (P : α → Prop) (x : Act K St SK α) (n : ℕ) : Prop :=
  ∀ d, Sp a (fun o => ∀ y, o.1 = .ok y → P y) (x.run d) n

namespace Toll
variable {P P' : α → Prop} {T : β → Prop} {x : Act K St SK α}
theorem mono (h : Toll a P x n) (hP : ∀ y, P y → P' y) (le : n ≤ m := by omega) : Toll a P' x m :=
  fun d => (h d).mono (fun _ e y z => hP y (e y z)) le
theorem still {x : ∀ K St SK, Act K St SK α} (h : Deskly x) : Toll a (fun _ => True) (x K St SK) 0 := fun d => by
  obtain ⟨g, e⟩ := h; rw [e]; exact fun _ _ => trivial
theorem pure' {y : α} (h : P y) : Toll a P (pure y : Act K St SK α) n := fun _ _ e => by cases e; exact h
theorem throw' (e) : Toll a P (throw e : Act K St SK α) n := fun _ => nofun
theorem bind {f : α → Act K St SK β} (h : Toll a P x m) (hf : ∀ y, P y → Toll a T (f y) (n - m)) (le : m ≤ n := by omega) :
    Toll a T (x >>= f) n := fun d => by
  rw [act_bind]
  refine SP.bind (h d) (fun ⟨r, d'⟩ e => ?_) le
  cases r; exacts [nofun, hf _ (e _ rfl) d']
theorem zb {x : ∀ K St SK, Act K St SK α} (h : Deskly x) {f : α → Act K St SK β} (hf : ∀ y, Toll a T (f y) n) :
    Toll a T (x K St SK >>= f) n := (still h).bind fun y _ => hf y
theorem ite {p : Prop} [Decidable p] {y} (h : Toll a P x n) (h' : Toll a P y n) : Toll a P (if p then x else y) n := by
  split <;> assumption
theorem party {p : Party K St SK α} (h : SpP a P p n) : Toll a P (Web.party p) n := fun d =>
  SP.map (sp_faulty h.run d.faults) (fun ⟨o, _⟩ e y z => by
    rcases o with _ | _ | o <;> cases z
    exact e _ rfl) le_rfl
theorem sent {p : Party K St SK α} {f : α → β} (h : SpP a P p n) (hf : ∀ y, P y → T (f y)) : Toll a T (f <$> Web.party p) n := by
  rw [map_eq_pure_bind]; exact (party h).bind (fun y e => pure' (hf y e)) le_rfl
theorem guarded {p : Party K St SK α} (h : SpP a P p n) : Toll a P (Web.guarded p) n := by
  rw [guarded_split]
  refine zb still_reserved fun _ => bind (P := fun r => ∀ y, r = .ok y → P y) (m := n) (fun d => ?_) (fun r e => ?_) le_rfl
  · rw [act_lift]; exact SP.map (party h d) (fun _ e y z => by cases z; exact e) le_rfl
  · have z : Toll a P (ExceptT.mk (pure r) : Act K St SK α) (n - n) := fun _ => e
    have := zb (Deskly.read'.bind fun x => Deskly.get'.bind fun d => Deskly.write' (x - d.rate.every)).lift fun _ => z
    have k {β} (x : Act K St SK β) (y : Act K St SK α) : (discard x >>= fun _ => y) = x >>= fun _ => y := bind_map_left ..
    unfold settled
    rcases r with (_ | (_|_|_|_|_|_|_|_)) | _ <;> first | exact z | (simp only [Bool.false_eq_true, if_false, k]; exact this)
end Toll

theorem still_heard (r) : Deskly fun _ _ _ => heard r := by
  rcases r with (_ | (_|_|_|_|_|_|_|_)) | x <;> first | exact .mk _ | (unfold heard; dsimp only; split <;> exact .mk _)

def small : Account.Job St → Prop
  | .check p .. => p.states.length ≤ 2
  | .set p s _ => p.states.length ≤ 2 ∧ s.length ≤ 32
def fine : Next St → Prop
  | .send _ j => small j
  | .passed n => n.secret.length ≤ 32
  | .done _ => True
def most (a : Price) : ℕ := a.block * 4 + a.rand * 2 + a.hard + a.start * 2 + a.fin * 2

theorem set_toll (w : Web K) (account pw) {keep} (h : ∀ s ∈ keep, s.length ≤ 32) (old) :
    Toll a fine (Account.set shape w account pw keep old : Act K St SK _) (most a) := by
  have : SpP a (fun o => o.2.1.states.length ≤ 2 ∧ o.2.2.length ≤ 32) (enrol shape w account pw keep : Party K St SK _)
      (most a) := by
    unfold most
    cases keep with
    | some s => exact (enrol_cost shape w account pw).mono fun _ e => ⟨e.1, e.2 ▸ h s rfl⟩
    | none => exact (SpP.rand 32).bind fun s e => (enrol_cost shape w account pw (s := s)).mono fun _ x => ⟨x.1, by rw [x.2, e]⟩
  exact .sent this fun _ e => e

theorem renew_toll (w : Web K) {n : Renewal} (h : n.secret.length ≤ 32) :
    Toll a fine (Account.renew shape w n : Act K St SK _) (most a) := .zb .ready' fun _ => by
  cases n.handle
  · exact set_toll shape w _ _ (by simpa using h) _
  · exact (Toll.sent (rekey_cost shape ..) fun _ e => ⟨e.1, e.2 ▸ h⟩).mono (fun _ => id) (by unfold most; omega)

theorem begin_toll (w : Web K) (x) : Toll a fine (Account.begin shape w x : Act K St SK _) (most a) := by
  have v account pw r {f : _ → Next St} (hf : ∀ o, o.2.1.states.length ≤ 2 → fine (f o)) :
      Toll a fine (f <$> party (verify shape w account pw r) : Act K St SK _) (most a) :=
    (Toll.sent (verify_cost shape ..) fun _ e => hf _ (e.trans one_le_two)).mono (fun _ => id) (by unfold most; omega)
  have t account pw new : Toll a fine (Account.test shape w account pw new : Act K St SK _) (most a) := by
    refine .zb (.lookup' _) fun r => ?_
    cases r
    · exact v _ _ _ fun _ => id
    dsimp only
    split
    · exact .ite (v _ _ _ fun _ => id) ((Toll.party (SpP.lift _)).bind fun _ _ => v _ _ _ fun _ => id)
    · exact .throw' _
  unfold Account.begin
  refine .ite (fun _ => nofun) (.zb .ready' fun _ => ?_)
  cases x
  · exact .zb (.lookup' _) fun _ => .ite (.throw' _) (set_toll shape w _ _ (by simp) _)
  all_goals exact t _ _ _

theorem resume_toll (r) {j : Account.Job St} (h : small j) : Toll a fine (Account.resume r j : Act K St SK _) (most a) := by
  cases j with
  | check p rec new mv =>
    refine .zb (still_heard r) fun _ => (Toll.guarded (verified_cost 2 _ _ h)).bind (fun o e => ?_) (by unfold most; omega)
    cases rec
    · exact .throw' _
    · refine .zb (.lookup' _) fun _ => .ite (.throw' _) ?_
      cases new; exacts [.pure' trivial, .pure' e]
  | set =>
    exact .zb (still_heard r) fun _ => (Toll.guarded (enrolled_cost 2 _ h.1 h.2)).bind
      (fun _ _ => .zb (.swap' ..) fun _ => .pure' trivial) (by unfold most; omega)

def Box.Small (s : Box K St) : Prop := (∀ j, some j ∈ s.jobs → small j) ∧ ∀ n, some n ∈ s.renewals → n.secret.length ≤ 32

theorem serve_toll (c d e) {s : Box K St} (h : s.Small) :
    Sp a (·.2.Small) (serve shape c d e s : Hon K St SK _) (a.load + most a) := by
  have run (t : Box K St) (ht : t.Small) (p : Web K → Act K St SK (Next St)) (hp : ∀ w, Toll a fine (p w) (most a)) :
      Sp a (·.2.Small) (t.run c d p) (a.load + most a) := by
    refine SP.bind (web_cost _ _).run fun r _ => ?_
    cases r
    · exact ht
    refine SP.map (hp _ _) (fun ⟨o, _⟩ e => ?_) (by omega)
    rcases o with _ | _ | _ | _
    · exact ht
    · exact ⟨fun j z => (List.mem_append.1 z).elim (ht.1 j) fun z => by cases List.mem_singleton.1 z; exact e _ rfl, ht.2⟩
    · exact ⟨ht.1, fun j z => (List.mem_append.1 z).elim (ht.2 j) fun z => by cases List.mem_singleton.1 z; exact e _ rfl⟩
    · exact ht
  cases e with
  | visit v => exact run s h _ fun w => begin_toll shape w v
  | renew j =>
    simp only [serve]
    cases g : s.renewals[j]?.join
    · exact h
    · exact run { s with renewals := s.renewals.set j none }
        ⟨h.1, fun y z => h.2 y ((List.mem_or_eq_of_mem_set z).resolve_right (by simp))⟩ _ fun w =>
        renew_toll shape w (h.2 _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 g)))
  | answer j r =>
    simp only [serve]
    cases g : s.jobs[j]?.join
    · exact h
    · exact run { s with jobs := s.jobs.set j none }
        ⟨fun y z => h.1 y ((List.mem_or_eq_of_mem_set z).resolve_right (by simp)), h.2⟩ _ fun w =>
        resume_toll r (h.1 _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 g)))
  | lose => exact h
  | load => exact SP.map (SP.ask _) (fun _ _ => h) (by simp [Price.of])

variable {Leak : Type} {M : Model Bytes H} (S : Scheme Bytes H Leak) (hard)

theorem cells_cost {cL cB cF qH q : ℕ} (hS : S.ClientCosts cL cB cF) (own) {A : Adv M Leak _ _ Bool}
    (hH : Model.Hashes A qH) (hq : Model.Calls A (Sum.elim (fun _ => 1) fun _ => 0) q) :
    Model.Hashes (onCells shape S hard own A).prune (qH + (cL + 2 * cB + 2 * cF + 8) * q) := by
  set B := cL + 2 * cB + 2 * cF + 8
  let a : Price := { block := 1, load := cL, start := cB, fin := cF, gen := B + 1, eval := B + 1 }
  let w : Call S.CK S.St S.SK ⊕ Bytes → ℕ := Sum.elim a.of fun _ => 0
  let fit : ∀ x : Call S.CK S.St S.SK ⊕ Bytes, SumR Call.Ans (fun _ => Block) x → Prop | .inl x => x.fit | .inr _ => fun _ => True
  have hon' {β} {P : β → Prop} {p : Hon S.CK S.St S.SK β} (h : Sp a P p B) : SP w fit P (Reads.hon p) B :=
    SP.subst (fun x => SP.ask (w := w) (fit := fit) (.inl x)) h
  have one c d e (s : Box S.CK S.St) (h : s.Small) : Sp a (·.2.Small) (serve shape c d e s : Hon S.CK S.St S.SK _) B :=
    (serve_toll shape c d e h).mono (fun _ => id) (by simp only [most, a, B]; omega)
  have step (x s) (h : s.1.2.Small) : SP w fit (·.2.1.2.Small) (cellStep (SK := S.SK) shape own x s) B := by
    obtain ⟨⟨v, s⟩, t⟩ := s
    cases x <;> simp only [cellStep]
    · refine .ite (fun _ => h) fun _ => SP.map (P := (·.2.Small)) ?_ (fun _ => id) le_rfl
      split
      · refine SP.bind (P := fun _ => True) (m := 0) ?_ fun x _ => hon' (SP.subst ?_ (one _ _ _ _ h))
        · cases t _; exacts [(SP.ask (w := w) (fit := fit) (.inr _)).mono (fun _ _ => trivial) le_rfl, trivial]
        · rintro (b | _ | _ | _)
          · exact .ite (fun _ => trivial) fun _ => SP.ask (w := a.of) (fit := Call.fit) (.block b)
          all_goals exact SP.ask _
      · exact hon' (one _ _ _ _ h)
    · split
      · refine .ite (fun _ => h) fun _ => SP.map (P := fun _ => True) (m := 0) ?_ (fun _ _ => h) (Nat.zero_le _)
        exact .ite (fun _ => (SP.coin _).mono fun _ _ => trivial) fun _ =>
          (SP.ask (w := w) (fit := fit) (.inr _)).mono (fun _ _ => trivial) le_rfl
      · exact h
  have al {β} {P : β → Prop} {c : Comp Bytes H β} {n} (h : SP (fun _ => 1) (fun _ _ => True) P c n) :
      SP (Sum.elim (Sum.elim M.cost fun _ => 1) fun _ => 0) (fun _ _ => True) P (alone (hon c) : Cells M β) n :=
    SP.subst (w := Sum.elim M.cost fun _ => 1) (fit := fun _ _ => True) (fun _ => ⟨le_rfl, fun _ _ => trivial⟩)
      (SP.subst (fun _ => ⟨le_rfl, fun _ _ => trivial⟩) h)
  refine SP.prune (P := fun _ => True) (SP.map (SP.sim (fit := fun _ _ => True)
    (fun s : ((Watch × Box S.CK S.St) × (Bytes → Option Block)) × List Leak => s.1.1.2.Small) ?_
    (.of_cost (hH.add (hq.smul B))) ⟨nofun, nofun⟩) (fun _ _ => trivial) le_rfl)
  rintro (x | x | x) s h
  · exact ⟨by simp, fun _ _ => ⟨trivial, h⟩⟩
  · refine SP.map (SP.sim_le (B := B) ?_ (step x s.1 h) le_rfl s.2) (fun _ e => ⟨trivial, e⟩) (by simp)
    rintro ((b | n | _ | _ | _ | _ | _ | _ | _) | x) s hb
    · exact al (SP.map (SP.ask _) (fun _ _ => trivial) le_rfl)
    · exact al (SP.map (SP.coin _) (n := 0) fun _ e => length_bytes e)
    · exact al trivial
    · exact absurd hb (Nat.not_succ_le_self _)
    · exact al trivial
    · exact absurd hb (Nat.not_succ_le_self _)
    · exact al ((SP.of_cost ((hS.validate ..).map _)).mono (fun _ _ => trivial) le_rfl)
    · exact al ((SP.of_cost ((hS.blind ..).map _)).mono (fun _ _ => trivial) le_rfl)
    · exact al ((SP.of_cost ((hS.finalize ..).map _)).mono (fun _ _ => trivial) le_rfl)
    · exact ⟨le_rfl, fun _ _ => trivial⟩
  · exact And.intro trivial h

/-! ### Linearity -/
section
variable {K' St' SK' S : Type} {F : Maps K St SK K' St' SK'}

def jobMap (g : St → St') : Account.Job St → Account.Job St'
  | .check p x y z => .check (p.map g) x y z
  | .set p x y => .set (p.map g) x y
def jobHeld : Account.Job St → List St | .check p .. | .set p .. => p.held
def nextMap (g : St → St') : Next St → Next St'
  | .send m j => .send m (jobMap g j)
  | .passed n => .passed n
  | .done k => .done k
def nextHeld : Next St → List St | .send _ j => jobHeld j | _ => []

theorem nat_set (w x pw k o) : NatA F (nextMap F.st) (Account.set shape w x pw k o) (Account.set shape (w.map F.k) x pw k o) :=
  (NatA.party (nat_enrol ..)).map fun _ => rfl
theorem nat_test (w x pw n) : NatA F (nextMap F.st) (Account.test shape w x pw n) (Account.test shape (w.map F.k) x pw n) := by
  have this (k) : (((w.map F.k).key :: (w.map F.k).older).lookup k).isSome = ((w.key :: w.older).lookup k).isSome :=
    (congrArg Option.isSome (NatP.lookup_map F.k (w.key :: w.older) k)).trans (Option.isSome_map ..)
  refine .sbind (.lookup' x) fun r => ?_
  cases r
  · exact (NatA.party (nat_verify ..)).map fun _ => rfl
  dsimp only
  split
  · rw [this]
    exact .ite ((NatA.party (nat_verify ..)).map fun _ => rfl)
      ((NatA.party (m := id) (.lift _)).bind fun _ => (NatA.party (nat_verify ..)).map fun _ => rfl)
  · exact .throw' _
theorem nat_begin (w x) : NatA F (nextMap F.st) (Account.begin shape w x) (Account.begin shape (w.map F.k) x) := by
  unfold Account.begin
  refine .ite (fun _ => .pure' rfl) (.sbind .ready' fun _ => ?_)
  cases x
  exacts [.sbind (.lookup' _) fun _ => .ite (.throw' _) (nat_set shape _ _ _ _ _), nat_test shape _ _ _ _, nat_test shape _ _ _ _]
theorem nat_renew (w n) : NatA F (nextMap F.st) (Account.renew shape w n) (Account.renew shape (w.map F.k) n) :=
  .sbind .ready' fun _ => by
    cases n.handle; exacts [nat_set shape _ _ _ _ _, (NatA.party (nat_rekey ..)).map fun _ => rfl]
theorem nat_resume (r j) : NatA F (nextMap F.st) (Account.resume r j) (Account.resume r (jobMap F.st j)) := by
  cases j with
  | check p rec new mv =>
    refine .sbind (still_heard r) fun _ => (NatA.guarded (nat_verified ..)).bind fun o => ?_
    cases rec
    · exact .throw' _
    · refine .sbind (.lookup' p.account) fun _ => .ite (.throw' _) ?_
      cases new <;> exact .pure' rfl
  | set p s old =>
    exact .sbind (still_heard r) fun _ => (NatA.guarded (nat_enrolled ..)).bind fun x =>
      .sbind (.swap' p.account old x) fun _ => .pure' rfl

theorem tr_set (w x pw k o) : TrA [] (Account.set shape w x pw k o : Act K (S × ℕ) SK _) nextHeld :=
  (TrA.party (tr_enrol ..)).map fun _ => rfl
theorem tr_test (w x pw n) : TrA [] (Account.test shape w x pw n : Act K (S × ℕ) SK _) nextHeld := by
  refine .sbind (.lookup' x) fun r => ?_
  cases r
  · exact (TrA.party (tr_verify ..)).map fun _ => rfl
  dsimp only
  split
  · exact .ite ((TrA.party (tr_verify ..)).map fun _ => rfl)
      ((TrA.party (post := fun _ => []) (.lift _)).bind fun _ => (TrA.party (tr_verify ..)).map fun _ => rfl)
  · exact .throw' _
theorem tr_begin (w x) : TrA [] (Account.begin shape w x : Act K (S × ℕ) SK _) nextHeld := by
  unfold Account.begin
  refine .ite (.bind (mid := fun _ => []) (.throw' _) fun _ => ?_) ?_ <;> refine .sbind .ready' fun _ => ?_ <;> cases x <;>
    first | exact .sbind (.lookup' _) fun _ => .ite (.throw' _) (tr_set shape _ _ _ _ _) | exact tr_test shape _ _ _ _
theorem tr_renew (w n) : TrA [] (Account.renew shape w n : Act K (S × ℕ) SK _) nextHeld :=
  .sbind .ready' fun _ => by
    cases n.handle; exacts [tr_set shape _ _ _ _ _, (TrA.party (tr_rekey ..)).map fun _ => rfl]
theorem tr_resume (r j) : TrA (jobHeld j) (Account.resume r j : Act K (S × ℕ) SK _) nextHeld := by
  cases j with
  | check p rec new mv =>
    refine .sbind (still_heard r) fun _ => (TrA.guarded (tr_verified ..)).bind fun o => ?_
    cases rec
    · exact .throw' _
    · refine .sbind (.lookup' _) fun _ => .ite (.throw' _) ?_
      cases new <;> exact .pure' (.refl _)
  | set p s old =>
    exact .sbind (still_heard r) fun _ => (TrA.guarded (tr_enrolled ..)).bind fun x =>
      .sbind (.swap' p.account old x) fun _ => .pure' (.refl _)

def Box.map (f : K → K') (g : St → St') (s : Box K St) : Box K' St' :=
  ⟨s.decoy, s.keys.map (Prod.map id f), s.records, s.jobs.map (Option.map (jobMap g)), s.renewals⟩
def Box.held (s : Box K St) : List St := s.jobs.flatMap fun j => j.elim [] jobHeld

theorem nat_serve (c d e) (he : ∀ x y, e ≠ .load x y) (s : Box K St) :
    Nat' F (Prod.map id (Box.map F.k F.st)) (serve shape c d e s) (serve shape c d e (s.map F.k F.st)) := by
  have h (s : Box K St) {p p'} (h : ∀ w, NatA F (nextMap F.st) (p w) (p' (w.map F.k))) :
      Nat' F (Prod.map id (Box.map F.k F.st)) (s.run c d p) ((s.map F.k F.st).run c d p') := by
    refine (Nat'.run (nat_web _ _)).bind ?_
    rintro (_ | w)
    · exact .pure' rfl
    · refine (h w _).map ?_
      rintro ⟨_ | _ | _ | _, _⟩ <;> simp [Box.map, Box.after, Except.map, nextMap]
  cases e with
  | visit v => exact h s fun w => nat_begin shape w v
  | renew j =>
    exact .elim_id _ (.pure' rfl) fun n => h { s with renewals := s.renewals.set j none } fun w =>
      nat_renew shape w n
  | answer j r =>
    have e : (s.map F.k F.st).jobs[j]?.join = s.jobs[j]?.join.map (jobMap F.st) := by
      simp only [Box.map, List.getElem?_map]; rcases s.jobs[j]? with _ | _ | _ <;> rfl
    simp only [serve, e]
    refine .elim _ (.pure' rfl) fun job => ?_
    have := h { s with jobs := s.jobs.set j none } (p := fun _ => Account.resume r job)
      (p' := fun _ => Account.resume r (jobMap F.st job)) fun _ => nat_resume r job
    simp only [Box.map, List.map_set] at this; exact this
  | lose => exact .pure' rfl
  | load => exact (he _ _ rfl).elim

theorem tr_serve (c d e) (he : ∀ x y, e ≠ .load x y) (s : Box K (S × ℕ)) :
    Tr s.held (serve shape c d e s : Hon K _ SK _) fun o => o.2.held := by
  have h (s : Box K (S × ℕ)) {p : Web K → Act K _ SK _} {pre} (h : ∀ w, TrA pre (p w) nextHeld) :
      Tr (pre ++ s.held) (s.run c d p) fun o => o.2.held := by
    refine .calm_bind (Tr.calm_run (tr_web _ _)) ?_
    rintro (_ | w)
    · exact .pure' (List.sublist_append_right ..).subperm
    · refine .map s.held (h w _) (.refl _) ?_
      rintro ⟨_ | _ | _ | _, _⟩ <;>
        simp [Box.held, Box.after, Except.toOption, nextHeld, List.Subperm.refl, List.perm_append_comm.subperm]
  cases e with
  | visit v => exact h s fun w => tr_begin shape w v
  | renew j =>
    simp only [serve]
    cases s.renewals[j]?.join
    · exact .pure' (.refl _)
    · exact h { s with renewals := s.renewals.set j none } fun w => tr_renew shape w _
  | answer j r =>
    simp only [serve]
    rcases e : s.jobs[j]?.join with _ | job
    · exact .pure' (.refl _)
    · have := (flatMap_set (fun j : Option (Account.Job (S × ℕ)) => j.elim [] jobHeld) s.jobs (Option.join_eq_some_iff.1 e) none).subperm
      exact (h { s with jobs := s.jobs.set j none } fun _ => tr_resume r job).mono [] (by rw [List.append_nil]; exact this)
        fun _ => by simp [List.Subperm.refl]
  | lose => exact .pure' (.refl _)
  | load => exact (he _ _ rfl).elim
end

theorem probing_linear (b j) : (probing shape b j).Linear := fun K S SK => by
  refine ⟨fun x y T => x.1 = y.1 ∧ ∃ s₀ : Box (In T.ks) (S × ℕ), x.2 = s₀.map (·.1.1) Prod.fst ∧
      y.2 = s₀.map (·.1.2) Prod.snd ∧ Own T.sts s₀.held,
    .rand _ fun r => .pure ⟨rfl, { decoy := r }, rfl, rfl, by simp [Own, Box.held]⟩, ?_,
    fun _ _ _ _ h => h, fun _ _ _ _ h => congrArg _ h.1⟩
  rintro q ⟨w, _⟩ ⟨_, _⟩ T ⟨rfl, s, rfl, rfl, o⟩
  have ref {K'} (f : In T.ks → K') {S'} (g : S × ℕ → S') : (s.map f g).ref = s.ref := by
    funext i; simp only [Box.ref, Box.map, List.getElem?_map]; cases s.keys[i]? <;> rfl
  have job {K'} (f : In T.ks → K') {S'} (g : S × ℕ → S') (j : ℕ) (p : Bytes → Bool) :
      (s.map f g).jobs[j]?.join.any (p <| account ·) = s.jobs[j]?.join.any (p <| account ·) := by
    simp only [Box.map, List.getElem?_map]; rcases s.jobs[j]? with _ | _ | _ | _ <;> rfl
  have our {K'} (f : In T.ks → K') {S'} (g : S × ℕ → S') (x) : ours w (s.map f g) x = ours w s x := by
    cases x <;> simp only [ours, job _ _ _ fun y => (w.asked y).isSome]
  rcases q with ⟨c, d, x⟩ | ⟨c, a, x⟩ <;> simp only [probing, probe, Watch.lets, ref, our]
  · split
    · exact .pure ⟨rfl, rfl, s, rfl, rfl, o⟩
    rw [map_eq_pure_bind, map_eq_pure_bind]
    by_cases he : ∀ y z, x ≠ .load y z
    · refine (lin_of (nat_serve (F := toReal _ _) shape c d x he _) (nat_serve (F := toNum _ _) shape c d x he _)
        ((tr_serve (SK := In T.sks) shape c d x he s).out T.sts [] (by simpa using o))).bind ?_
      rintro _ _ _ ⟨p, t', rfl, rfl, rfl, o⟩
      exact .pure ⟨rfl, rfl, p.2, rfl, rfl, by simpa using o⟩
    · simp only [not_forall, not_not] at he
      obtain ⟨pk, kref, rfl⟩ := he
      refine .validate _ _ fun r => .pure ?_
      let up (new) : Box (In (T.ks ++ [r])) (S × ℕ) :=
        ⟨s.decoy, s.keys.map (Prod.map id (In.up _)) ++ new, s.records, s.jobs, s.renewals⟩
      cases r with
      | none =>
        exact ⟨rfl, rfl, up [], congrArg (Box.mk _ · _ _ _) (by erw [List.map_append, List.map_map]; rfl),
          congrArg (Box.mk _ · _ _ _) (by erw [List.map_append, List.map_map]; rfl), o⟩
      | some k =>
        exact ⟨rfl, rfl, up [(kref, In.new _ k)], congrArg (Box.mk _ · _ _ _) (by erw [List.map_append, List.map_map]; rfl),
          congrArg (Box.mk _ · _ _ _) (by erw [List.map_append, List.map_map]; rfl), o⟩
  · refine .pure ?_
    repeat' split
    all_goals first | exact ⟨trivial, rfl, s, rfl, rfl, o⟩ | exact ⟨trivial, rfl, { s with records := Function.update s.records a (some _) }, rfl, rfl, o⟩

end Sylvanite.Pw.Probe
