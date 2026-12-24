import Sylvanite.Proof.Math.Passwords.BridgeDefs
/-!
Renaming keys and sessions: `Nat'` says a program commutes with a renaming `Maps`, and `NatP` says it of parties.
Lemmas for `Lin`: `Nat'` and `NatP` for the programs of the parties.
-/
namespace Sylvanite.Pw
open Final

structure Maps (K St SK K' St' SK' : Type) where
  k : K → K'
  st : St → St'
  sk : SK → SK'

variable {K St SK K' St' SK' α β γ δ ι ι' : Type} (F : Maps K St SK K' St' SK')

def Call.map : Call K St SK → Call K' St' SK'
  | .block s => .block s
  | .rand n => .rand n
  | .hard c s y => .hard c s y
  | .oprf .gen => .oprf .gen
  | .oprf (.corrupt sk) => .oprf (.corrupt (F.sk sk))
  | .oprf (.evaluate sk t r) => .oprf (.evaluate (F.sk sk) t r)
  | .oprf (.validate pk r) => .oprf (.validate pk r)
  | .oprf (.blind k t x) => .oprf (.blind (F.k k) t x)
  | .oprf (.finalize st r) => .oprf (.finalize (F.st st) r)

def Call.ans : ∀ q : Call K St SK, q.Ans → (q.map F).Ans
  | .block _, r => r
  | .rand _, r => r
  | .hard .., r => r
  | .oprf .gen, r => r.map (Prod.map F.sk id)
  | .oprf (.corrupt _), r => r
  | .oprf (.evaluate ..), r => r
  | .oprf (.validate ..), r => r.map F.k
  | .oprf (.blind ..), r => r.map (Prod.map id F.st)
  | .oprf (.finalize ..), r => r

/-- `c'` is `c` with keys and sessions renamed by `F`, and its result is `m` of the result of `c`. -/
def Nat' (m : α → β) : Hon K St SK α → Hon K' St' SK' β → Prop
  | .pure a, c' => c' = .pure (m a)
  | .query q k, c' => ∃ k', c' = .query (q.map F) k' ∧ ∀ r, Nat' m (k r) (k' (q.ans F r))
  | .sample p k, c' => ∃ k', c' = .sample p k' ∧ ∀ r, Nat' m (k r) (k' r)

def NatP (m : α → β) (c : Party K St SK α) (c' : Party K' St' SK' β) : Prop := Nat' F (Except.map m) c.run c'.run

namespace Nat'
variable {F}
theorem pure' {m : α → β} {a b} (h : b = m a) : Nat' F m (pure a) (pure b) := congrArg _ h
theorem bind {m : α → β} {n : γ → δ} {c c' f f'} (h : Nat' F m c c') (hf : ∀ a, Nat' F n (f a) (f' (m a))) :
    Nat' F n (c >>= f) (c' >>= f') := by
  induction c generalizing c' with
  | pure a => cases h; exact hf a
  | query q k ih => obtain ⟨k', rfl, h⟩ := h; exact ⟨_, rfl, fun r => ih r (h r)⟩
  | sample p k ih => obtain ⟨k', rfl, h⟩ := h; exact ⟨_, rfl, fun r => ih r (h r)⟩
theorem map {m : α → β} {n : γ → δ} {c c'} {f : α → γ} {f' : β → δ} (h : Nat' F m c c')
    (hf : ∀ a, f' (m a) = n (f a)) : Nat' F n (f <$> c) (f' <$> c') := h.bind fun a => pure' (hf a)
theorem congr {m m' : α → β} {c c'} (h : Nat' F m c c') (e : ∀ a, m a = m' a) : Nat' F m' c c' := funext e ▸ h
theorem ask (q : Call K St SK) : Nat' F (q.ans F) (Comp.ask q) (Comp.ask (q.map F)) := ⟨_, rfl, fun _ => rfl⟩
theorem coin (p : PMF α) : Nat' F id (Comp.coin p) (Comp.coin p) := ⟨_, rfl, fun _ => rfl⟩
theorem rand (n) : Nat' F id (Comp.ask (R := Call.Ans) (.rand n)) (Comp.ask (R := Call.Ans) (.rand n)) := ask (.rand n)
theorem corrupt (sk) : Nat' F id (Comp.ask (R := Call.Ans) (.oprf (.corrupt sk)))
    (Comp.ask (R := Call.Ans) (.oprf (.corrupt (F.sk sk)))) := ask (.oprf (.corrupt sk))
theorem run {m : α → β} {c c'} (h : NatP F m c c') : Nat' F (Except.map m) c.run c'.run := h
theorem run_id {c c'} (h : NatP F (id : α → α) c c') : Nat' F id c.run c'.run :=
  congr h fun a => by cases a <;> rfl
theorem ite {m : α → β} {p : Prop} [Decidable p] {a b a' b'} (h : p → Nat' F m a a') (h' : ¬ p → Nat' F m b b') :
    Nat' F m (if p then a else b) (if p then a' else b') := by split_ifs with e; exacts [h e, h' e]
theorem elim {m : α → β} {g : ι → ι'} (o : Option ι) {a a' f f'} (h : Nat' F m a a')
    (h' : ∀ i, Nat' F m (f i) (f' (g i))) : Nat' F m (o.elim a f) ((o.map g).elim a' f') := by
  cases o; exacts [h, h' _]
theorem elim_id {m : α → β} (o : Option ι) {a a' f f'} (h : Nat' F m a a')
    (h' : ∀ i, Nat' F m (f i) (f' i)) : Nat' F m (o.elim a f) (o.elim a' f') := by cases o; exacts [h, h' _]

/-- The maps for secret keys that carry their reference. -/
def _root_.Sylvanite.Pw.Maps.keyed (F : Maps K St SK K' St' SK') : Maps K St (Key SK) K' St' (Key SK') :=
  ⟨F.k, F.st, Prod.map id F.sk⟩

theorem logged {m : α → β} {c c'} (h : Nat' F.keyed m c c') (l) :
    Nat' F (Prod.map m id) (c.sim logged l) (c'.sim logged l) := by
  induction c generalizing c' l with
  | pure a => cases h; rfl
  | sample p k ih => obtain ⟨k', rfl, h⟩ := h; exact ⟨_, rfl, fun r => ih r (h r) l⟩
  | query q k ih =>
    obtain ⟨k', rfl, h⟩ := h
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _
    case oprf.gen => exact ⟨_, rfl, fun r => by cases r <;> exact ih _ (h _) _⟩
    all_goals exact ⟨_, rfl, fun r => ih _ (h _) _⟩
end Nat'

namespace NatP
variable {F}
theorem pure' {m : α → β} {a b} (h : b = m a) : NatP F m (pure a) (pure b) := Nat'.pure' (congrArg _ h)
theorem throw' {m : α → β} (e) : NatP F m (throw e) (throw e) := Nat'.pure' rfl
theorem bind {m : α → β} {n : γ → δ} {c c' f f'} (h : NatP F m c c') (hf : ∀ a, NatP F n (f a) (f' (m a))) :
    NatP F n (c >>= f) (c' >>= f') :=
  Nat'.bind h fun a => by cases a; exacts [Nat'.pure' rfl, hf _]
theorem bind_id {n : γ → δ} {c c' f f'} (h : NatP F (id : α → α) c c') (hf : ∀ a, NatP F n (f a) (f' a)) :
    NatP F n (c >>= f) (c' >>= f') := h.bind hf
theorem map {m : α → β} {n : γ → δ} {c c'} {f : α → γ} {f' : β → δ} (h : NatP F m c c')
    (hf : ∀ a, f' (m a) = n (f a)) : NatP F n (f <$> c) (f' <$> c') := by
  simp only [map_eq_pure_bind]; exact h.bind fun a => pure' (hf a)
theorem map_id {c c'} {f : α → γ} (h : NatP F id c c') : NatP F id (f <$> c) (f <$> c') := h.map fun _ => rfl
theorem discard' {m : α → β} {c c'} (h : NatP F m c c') : NatP F id (discard c) (discard c') := by
  simp only [discard, Functor.mapConst, Function.comp_def]; exact h.map fun _ => rfl
theorem lift' {m : α → β} {c c'} (h : Nat' F m c c') : NatP F m (ExceptT.lift c) (ExceptT.lift c') :=
  Nat'.map h fun _ => rfl
theorem call (q : Call K St SK) : NatP F (q.ans F) (call q) (call (q.map F)) := lift' (.ask q)
theorem ite {m : α → β} {p : Prop} [Decidable p] {a b a' b'} (h : p → NatP F m a a') (h' : ¬ p → NatP F m b b') :
    NatP F m (if p then a else b) (if p then a' else b') := by split_ifs with e; exacts [h e, h' e]
theorem mapM {m : α → β} {g : ι → ι'} {f : ι → Party K St SK α} {f' : ι' → Party K' St' SK' β} (l : List ι)
    (h : ∀ i, NatP F m (f i) (f' (g i))) : NatP F (List.map m) (l.mapM f) ((l.map g).mapM f') := by
  induction l with
  | nil => exact pure' rfl
  | cons i l ih => simp only [List.map_cons, List.mapM_cons]; exact (h i).bind fun _ => ih.bind fun _ => pure' rfl
theorem mapM_same {m : α → β} {f : ι → Party K St SK α} {f' : ι → Party K' St' SK' β} (l : List ι)
    (h : ∀ i, NatP F m (f i) (f' i)) : NatP F (List.map m) (l.mapM f) (l.mapM f') := by
  simpa using mapM (g := id) l h
theorem mapM_id {f : ι → Party K St SK α} {f' : ι → Party K' St' SK' α} (l : List ι)
    (h : ∀ i, NatP F id (f i) (f' i)) : NatP F id (l.mapM f) (l.mapM f') := by simpa using mapM_same l h
theorem elim_id {m : α → β} (o : Option ι) {a a' f f'} (h : NatP F m a a')
    (h' : ∀ i, NatP F m (f i) (f' i)) : NatP F m (o.elim a f) (o.elim a' f') := by cases o; exacts [h, h' _]
theorem need (m : α → β) (e) {o o'} (h : o' = Option.map m o) : NatP F m (need e o) (need e o') := by
  subst h; cases o; exacts [throw' e, pure' rfl]
theorem need_id (e) (o : Option α) : NatP F id (Pw.need e o) (Pw.need e o) := need id e (by simp)
theorem check (e p) : NatP F id (check e p) (check e p) := .ite (fun _ => pure' rfl) fun _ => throw' e
theorem lift (x : Except Err α) : NatP F id (lift x) (lift x) := Nat'.pure' (by cases x <;> rfl)
theorem lift_map (m : α → β) {x x'} (h : x' = Except.map m x) : NatP F m (Pw.lift x) (Pw.lift x') := Nat'.pure' h
theorem rand (n) : NatP F id (rand n) (rand n) := call (.rand n)
theorem hard (c s y) : NatP F id (Pw.call (.hard c s y)) (Pw.call (.hard c s y)) := call (.hard c s y)
theorem hash (n l f) : NatP F id (hash n l f) (hash n l f) := map (call (.block _)) fun _ => rfl
theorem mask (l f d) : NatP F id (mask l f d) (mask l f d) :=
  bind_id (mapM_id _ fun _ => hash ..) fun _ => pure' rfl
theorem input (p) : NatP F id (input p) (input p) := hash ..
theorem rw (c k t x y) : NatP F id (rw c k t x y) (rw c k t x y) :=
  bind_id (hash ..) fun _ => bind_id (hard ..) fun _ => hash ..
theorem enclose (k c s) : NatP F id (enclose k c s) (enclose k c s) :=
  bind_id (rand _) fun _ => bind_id (mask ..) fun _ => bind_id (hash ..) fun _ => pure' rfl
theorem disclose (k c s) : NatP F id (disclose k c s) (disclose k c s) :=
  bind_id (check ..) fun _ => bind_id (hash ..) fun _ => bind_id (check ..) fun _ => mask ..
theorem enrolment (sh k) : NatP F id (enrolment sh k) (enrolment sh k) := bind_id (need_id ..) fun _ => pure' rfl
theorem spend (r n t f k c q) : NatP F id (spend r n t f k c q) (spend r n t f k c q) :=
  bind_id (hash ..) fun _ => bind_id (lift _) fun _ => bind_id (check ..) fun _ => pure' rfl
theorem ask (sh r k t x) : NatP F (Prod.map id (Prod.map F.st id)) (ask sh (r, k) t x) (ask sh (r, F.k k) t x) :=
  bind_id (need_id ..) fun _ => bind (call (.oprf (.blind k t x))) fun _ => bind (need _ _ rfl) fun _ => bind_id (check ..) fun _ => pure' rfl
theorem finalize (ps b) : NatP F id (finalize ps b) (finalize (ps.map (Prod.map F.st id)) b) := by
  induction ps generalizing b with
  | nil => exact pure' rfl
  | cons p ps ih =>
    exact bind_id (check ..) fun _ => bind (call (.oprf (.finalize p.1 _))) fun _ => bind_id (need_id ..) fun _ =>
      bind_id (ih _) fun _ => pure' rfl
theorem agree (ps b) : NatP F id (agree ps b) (agree (ps.map (Prod.map F.st id)) b) :=
  bind_id (finalize ..) fun _ => bind_id (need_id ..) fun _ => bind_id (check ..) fun _ => pure' rfl
theorem answers (seen t ws) : NatP F id (answers seen t ws) (answers seen t (ws.map (Prod.map F.sk id))) := by
  induction ws with
  | nil => exact pure' rfl
  | cons w ws ih =>
    obtain ⟨sk, req, id, len⟩ := w
    simp only [Pw.answers, List.map_cons, Prod.map_apply, _root_.id]
    split
    · exact ih.map_id
    · refine bind (call (.oprf (.evaluate sk t req))) fun r => ?_
      cases r
      · exact pure' rfl
      · exact .ite (fun _ => pure' rfl) fun _ => ih.map_id

theorem lookup_map {α β γ} [BEq α] (f : β → γ) (l : List (α × β)) (a) :
    (l.map (Prod.map id f)).lookup a = (l.lookup a).map f := by
  induction l with
  | nil => rfl
  | cons p l ih => obtain ⟨x, y⟩ := p; simp only [List.map_cons, Prod.map_apply, List.lookup_cons, _root_.id]; split <;> simp [ih]

theorem evaluate {β} (sh keys seen t asks) {bud bud'} (b : β) (hb : ∀ n c b, NatP F id (bud n c b) (bud' n c b)) :
    NatP F id (evaluate sh keys seen t asks bud b) (evaluate sh (keys.map (Prod.map id F.sk)) seen t asks bud' b) := by
  unfold Pw.evaluate
  refine bind (mapM_same (m := Prod.map F.sk id) _ fun a => bind (need _ _ (lookup_map ..)) fun _ =>
    bind_id (need_id ..) fun _ => bind_id (check ..) fun _ => bind_id (hash ..) fun _ => pure' rfl) fun w => ?_
  have e : ∀ p : Bytes × ℕ → Bool, (w.map (Prod.map F.sk id)).countP (fun x => p x.2.2) = w.countP fun x => p x.2.2 :=
    fun p => by rw [List.countP_map]; rfl
  have k : NatP F id (Pw.answers seen t w >>= fun o => if o.2 = [] then pure (o.1, o.2, b) else
        bud o.2.length true b >>= fun b => pure (o.1, o.2, b))
      (Pw.answers seen t (w.map (Prod.map F.sk id)) >>= fun o => if o.2 = [] then pure (o.1, o.2, b) else
        bud' o.2.length true b >>= fun b => pure (o.1, o.2, b)) :=
    bind_id (answers ..) fun _ => .ite (fun _ => pure' rfl) fun _ => bind_id (hb ..) fun _ => pure' rfl
  simp only [e fun i => ((seen i.1).filter (·.length = i.2)).isNone, pure_bind]
  exact .ite (fun _ => bind_id (hb ..).discard' fun _ => k) fun _ => k
end NatP

end Sylvanite.Pw
