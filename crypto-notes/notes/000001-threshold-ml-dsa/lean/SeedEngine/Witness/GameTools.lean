import SeedEngine.Witness.GameBase
import SeedEngine.Proof.HonestPromise
/-! # Controls in the game: tools

Rules that follow an environment call by call, in a variant of the engine and in all uses of the functionality at once. -/
noncomputable section
namespace SeedEngine.Witness
open Common Finset Function Classical Setting Proof.Promise
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {α β : Type}

/-- The table keeps its entries. -/
def Grows (T T' : Tb G) : Prop := ∀ z a, T z = some a → T' z = some a

theorem Grows.refl (T : Tb G) : Grows T T := fun _ _ => id
theorem Grows.trans {T T' T'' : Tb G} (h : Grows T T') (h' : Grows T' T'') : Grows T T'' := fun z a k => h' z a (h z a k)
theorem Grows.eq {T T' : Tb G} (h : Grows T T') {z a b} (k : T z = some a) (k' : T' z = some b) : b = a :=
  Option.some.inj (k'.symm.trans (h z a k))

/-! ## The real side -/

/-- All runs of a program over the hash end in `Q`. -/
def Ends : Prog G.Hash (Hash.Ans G) α → Tb G → (α → Tb G → Prop) → Prop
  | .ret a, T, Q => Q a T
  | .draw _ k, T, Q => ∀ b, Ends (k b) T Q
  | .ask z k, T, Q => ∀ a T', T' z = some a → Grows T T' → Ends (k a) T' Q

theorem ends_pure {a : α} {T : Tb G} {Q} : Ends (pure a) T Q ↔ Q a T := Iff.rfl

theorem ends_bind {p : Prog G.Hash (Hash.Ans G) α} {f : α → Prog G.Hash (Hash.Ans G) β} {T : Tb G} {Q} :
    Ends (p >>= f) T Q ↔ Ends p T fun a T' => Ends (f a) T' Q := by
  induction p generalizing T with
  | ret a => rfl
  | draw l k ih => exact forall_congr' fun b => ih b
  | ask z k ih => exact forall_congr' fun a => forall_congr' fun T' => imp_congr_right fun _ => imp_congr_right fun _ => ih a

theorem ends_map {p : Prog G.Hash (Hash.Ans G) α} {f : α → β} {T : Tb G} {Q} :
    Ends (f <$> p) T Q ↔ Ends p T fun a T' => Q (f a) T' := ends_bind (f := fun a => pure (f a))

theorem Ends.mono {p : Prog G.Hash (Hash.Ans G) α} {T : Tb G} {Q Q' : α → Tb G → Prop} (h : Ends p T Q)
    (k : ∀ a T', Q a T' → Q' a T') : Ends p T Q' := by
  induction p generalizing T with
  | ret a => exact k _ _ h
  | draw l f ih => exact fun b => ih b (h b)
  | ask z f ih => exact fun a T' e g => ih a (h a T' e g)

theorem Ends.support {p : Prog G.Hash (Hash.Ans G) α} {T : Tb G} {Q} (h : Ends p T Q) :
    ∀ r ∈ (lawWith (ro (Hash.law G)) p T).support, Q r.1 r.2 := by
  induction p generalizing T with
  | ret a => intro r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
  | draw l k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b) r hr
  | ask z k ih =>
    intro r hr
    obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih a.1 (h a.1 a.2 (ro_keeps ha).1 (ro_keeps ha).2) r hr

/-- All runs of an environment against the code `eng` end in `Q`. -/
def Runs (eng : Engine G) : Prog G.Call (Call.Ans G) α → G.Real → Tb G → (α → G.Real → Tb G → Prop) → Prop
  | .ret a, s, T, Q => Q a s T
  | .draw _ k, s, T, Q => ∀ b, Runs eng (k b) s T Q
  | .ask c k, s, T, Q => Ends (eng c s) T fun r T' => Runs eng (k r.1) r.2 T' Q

section Real
variable {eng : Engine G} {s : G.Real} {T : Tb G}

theorem runs_pure {a : α} {Q} : Runs eng (pure a) s T Q ↔ Q a s T := Iff.rfl

theorem runs_call {c : G.Call} {f : Call.Ans G c → Prog G.Call (Call.Ans G) α} {Q} :
    Runs eng (call c >>= f) s T Q ↔ Ends (eng c s) T fun r T' => Runs eng (f r.1) r.2 T' Q := Iff.rfl

theorem Runs.bind {p : Prog G.Call (Call.Ans G) α} {f : α → Prog G.Call (Call.Ans G) β} {Q}
    (h : Runs eng p s T fun a s' T' => Runs eng (f a) s' T' Q) : Runs eng (p >>= f) s T Q := by
  induction p generalizing s T with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih => exact Ends.mono h fun r T' e => ih r.1 e

theorem Runs.mono {p : Prog G.Call (Call.Ans G) α} {Q Q' : α → G.Real → Tb G → Prop} (h : Runs eng p s T Q)
    (k : ∀ a s' T', Q a s' T' → Q' a s' T') : Runs eng p s T Q' := by
  induction p generalizing s T with
  | ret a => exact k _ _ _ h
  | draw l f ih => exact fun b => ih b (h b)
  | ask c f ih => exact Ends.mono h fun r T' e => ih r.1 e

theorem Runs.support {p : Prog G.Call (Call.Ans G) α} {Q} (h : Runs eng p s T Q) :
    ∀ r ∈ (lawWith (under (ro (Hash.law G)) eng) p (s, T)).support, Q r.1 r.2.1 r.2.2 := by
  induction p generalizing s T with
  | ret a => intro r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
  | draw l k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b) r hr
  | ask c k ih =>
    intro r hr
    obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
    exact ih _ (Ends.support h b hb) r hr

/-- The first state of the honest parties. -/
def begin (t : G.Table) : G.Real :=
  ⟨t, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .unused, fun _ _ => none, fun _ _ _ _ => none, fun _ _ _ => none⟩

theorem sure {A : Prog G.Call (Call.Ans G) Prop} (h : ∀ t, Runs eng A (begin t) (fun _ => none) fun a _ _ => a) :
    (realWith X eng).law A True = 1 := by
  rw [Env.law_true]
  refine le_antisymm (mean_le _ fun _ _ => mean_ind_le_one _ _) (le_mean _ fun u hu => le_mean _ fun r hr => (ind_pos ?_).ge)
  obtain ⟨t, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
  obtain ⟨T, hT, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hT
  exact (h t).support r hr

theorem ends_fix {k Q} (h : Q ((), { s with known := some (s.known.getD k) }) T) : Ends (engine X (.fix k) s) T Q := h

theorem ends_draw {i Q} (hi : i ∉ G.corrupt) (hk : s.known.isSome)
    (h : ∀ a, Q (some a, { s with count := update s.count i (s.count i + 1), salt := update s.salt i (some a), stood := update s.stood i s.store }) T) :
    Ends (engine X (.draw i) s) T Q := by
  simp only [engine, if_pos (And.intro hi hk)]
  exact h

/-- A run that has just formed its name. -/
def opening (s : G.Real) (i : G.H) (y : G.Request) (priv : G.Priv) (rid : G.Dg) : G.Live :=
  let held (k : G.S) (c : G.Car k) := (y.prog.reads k c).bind fun _ => s.memory i (y.source k c).1 k (y.source k c).2
  ⟨y, priv, fun k c => (held k c).bind (·.value), fun k c => ((held k c).map (·.point)).getD 0, s.store.at (some i), ⟨rid, []⟩, 0,
    fun _ => none⟩

theorem ends_start {i x priv y Q} (hx : X.parse x = some y)
    (hf : y.Fits i (s.salt i) priv (fun g k o => (s.memory i g k o).bind (·.address)) (s.stood i))
    (h : ∀ rid T', T' (.name x) = some rid → Grows T T' →
      Q (some (rid, fun v => if v ∈ y.prog.targets ∧ v ≠ i then (s.table y.prog).join rid i v else 0),
        { s with salt := update s.salt i none, runs := put s.runs i (s.count i) (.joining (opening s i y priv rid)) }) T') :
    Ends (engine X (.start i x priv) s) T Q := by
  simp only [engine, hx, if_pos hf]
  exact h

/-- What a party sends in a program with no dealer, and its run after that. -/
def sending (X : G.Profile) (L : G.Live) (t : G.Table) (j : G.H) (y : G.Entry) : G.Sent × G.Live :=
  if L.view.len < L.req.prog.last then (.round (L.message t j y 0), { L with sent := L.message t j y 0 })
  else (.verdict fun w => if j ∈ L.req.prog.preparers ∧ w ∈ L.req.prog.targets ∧ w ≠ j then L.toward X t w j else 0, L)

theorem send_eq {L : G.Live} (hd : L.req.prog.dealers = ∅) (t j y) : L.send X t j y = pure (sending X L t j y) := by
  unfold Live.send sending
  by_cases h : L.view.len < L.req.prog.last
  · simp only [if_pos h, hd, notMem_empty, and_false, if_false]; rfl
  · simp only [if_neg h]

theorem ends_join {i n y entry L Q} (hL : s.runs i n = .joining L) (hd : L.req.prog.dealers = ∅)
    (hy : y = ∑ j ∈ L.req.prog.targets.erase i, (s.table L.req.prog).join L.view.rid j i)
    (h : let o := sending X L (s.table L.req.prog) i
          (entry (L.req.prog.early i (Program.held i ((s.table L.req.prog).src L.view.rid))))
      Q (o.1, { s with runs := put s.runs i n (.live o.2), joined := put s.joined i n (some (L.req.prog, L.view.rid)) }) T) :
    Ends (engine X (.join i n y entry) s) T Q := by
  simp only [engine, hL, if_pos hy, send_eq hd]
  exact h

/-- The view after one more reply, in a program with no dealer. -/
def _root_.SeedEngine.Setting.View.snoc (v : G.View) (m : G.Msg) (a : G.Dg × G.Coins) : G.View :=
  ⟨v.rid, v.steps ++ [(⟨m, a.2, 0, 0⟩, a.1)]⟩

theorem ends_reply {i n e entry L m Q} (hL : s.runs i n = .live L) (hd : L.req.prog.dealers = ∅)
    (hb : ∀ c, L.req.prog.blocks c = []) (lt : L.view.len < L.req.prog.last)
    (hm : X.read L.req.prog (L.view.len + 1) e = some m)
    (own : ∀ x, L.req.prog.when x = L.view.len + 1 → L.req.prog.owner x = some i →
      L.req.prog.keep (L.view.len + 1) m x = L.sent x)
    (test : ∀ r e, L.req.prog.test r e)
    (h : ∀ a T', T' (.chain (L.view.len + 1) L.view.now e) = some a → Grows T T' →
      let o := sending X
        { L with view := L.view.snoc (L.req.prog.keep (L.view.len + 1) m) (a.1, L.req.prog.coins (L.view.len + 1) a.2) }
        (s.table L.req.prog) i entry
      Q (o.1, { s with runs := put s.runs i n (.live o.2) }) T') :
    Ends (engine X (.reply i n e entry) s) T Q := by
  have nl : ¬ L.req.prog.Linked := by simp [Program.Linked, hd]
  simp only [engine, hL, if_pos lt, advance, hm]
  rw [if_neg (fun ⟨x, a, b, c⟩ => c (own x a b))]
  simp only [nl, false_and, if_false, hd, toList_empty, trees, ite_self, test, not_true, and_false, hb, List.length_nil,
    Nat.not_lt_zero, exists_false, or_self]
  intro a T' k g
  show Ends (Live.send X
    { L with view := L.view.snoc (L.req.prog.keep (L.view.len + 1) m) (a.1, L.req.prog.coins (L.view.len + 1) a.2) }
    (s.table L.req.prog) i entry >>= _) T' Q
  rw [send_eq (L := { L with
    view := L.view.snoc (L.req.prog.keep (L.view.len + 1) m) (a.1, L.req.prog.coins (L.view.len + 1) a.2) }) hd]
  exact h a T' k g

theorem ends_verdict {i n y L Q} (hL : s.runs i n = .live L) (len : L.view.len = L.req.prog.last)
    (got : ∀ p, L.req.prog.target p = some i → (L.got p).isSome)
    (hy : ∀ c ∈ X.rings L.req.prog, y c + L.toward X (s.table L.req.prog) i i c = 0)
    (h : Q ((), { s with
      runs := put s.runs i n (.passed L.view.rid (L.result (s.table L.req.prog) i))
      memory := update s.memory i (update (s.memory i) L.view.now (L.result (s.table L.req.prog) i).held) }) T) :
    Ends (engine X (.verdict i n y) s) T Q := by
  simp only [engine, hL, if_pos (And.intro len (And.intro got hy))]
  exact h

theorem ends_result {i n Q} (h : Q ((s.runs i n).result, s) T) : Ends (engine X (.result i n) s) T Q := h

theorem mix_self (t : G.Table) : t.mix t = t := by
  have : ∀ {β : Type} (k : G.Sets → β), pick (k G.plus) k = k := fun k => funext fun U => by
    unfold pick; split_ifs with h; exacts [h ▸ rfl, rfl]
  simp only [Table.mix, this, ite_self]

theorem ends_relabel {F c L Q} (hL : runOf s c = some L)
    (h : Ends (engine X c { s with
      hid := F L.view.rid (s.table L.req.prog), known := some fun _ => F L.view.rid (s.table L.req.prog) }) T fun r T' =>
      Q (r.1, { r.2 with hid := s.hid, known := s.known }) T') : Ends (relabel F X c s) T Q := by
  simp only [relabel, hL]
  exact ends_map.2 h
end Real

/-! ## The ideal side -/

/-- Any number of calls on the side of the adversary. -/
inductive Moves (X : G.Profile) (M : G.Program → G.Matching) (s : G.Func × Tb G) : G.Func × Tb G → Prop
  | refl : Moves X M s s
  | step {u u' : G.Func × Tb G} {c a} : Moves X M s u → Move X M u.1 u'.2 (.inr c) a u'.1 → Grows u.2 u'.2 → Moves X M s u'

theorem Moves.inv {J : G.Func → Prop} (k : ∀ s T c a s', J s → Move X M s T (.inr c) a s' → J s') {s s'} (h : Moves X M s s')
    (hs : J s.1) : J s'.1 := by
  induction h with
  | refl => exact hs
  | step _ m _ ih => exact k _ _ _ _ _ ih m

theorem Moves.grows {s s'} (h : Moves X M s s') : Grows s.2 s'.2 := by
  induction h with
  | refl => exact .refl _
  | step _ _ g ih => exact ih.trans g

/-- What a call of the environment does to the functionality, in any use. -/
def Step (X : G.Profile) (M : G.Program → G.Matching) (s s' : G.Func × Tb G) : (c : G.Call) → Call.Ans G c → Prop
  | .hash _, _ | .fix _, _ | .aside .., _ | .verdict .., _ => Moves X M s s'
  | .store k l v y, _ => Move X M s.1 s'.2 (.inl (.store k l v y)) () s'.1 ∧ Grows s.2 s'.2
  | .draw i, a => Move X M s.1 s'.2 (.inl (.draw i)) a s'.1 ∧ Grows s.2 s'.2
  | .start i x priv, a => ∃ b u, Move X M s.1 u.2 (.inl (.start i x priv)) b u.1 ∧ Grows s.2 u.2 ∧ Moves X M u s' ∧
      a.map Prod.fst = b.map Prod.fst
  | .join i n _ y, _ => Moves X M ({ s.1 with entry := put s.1.entry i n (some y) }, s.2) s'
  | .reply i n _ y, _ => Moves X M ({ s.1 with entry := put s.1.entry i n (some fun _ => y) }, s.2) s'
  | .result i n, a => a = outcome (s.1.stand i n) ∧ s' = s
  | .peek i n late, a => a = peeked s.1 i n late ∧ s' = s

/-- All runs of an environment in all uses of the functionality end in `Q`. -/
def Always (X : G.Profile) (M : G.Program → G.Matching) :
    Prog G.Call (Call.Ans G) α → G.Func × Tb G → (α → G.Func × Tb G → Prop) → Prop
  | .ret a, s, Q => Q a s
  | .draw _ k, s, Q => ∀ b, Always X M (k b) s Q
  | .ask c k, s, Q => ∀ a s', Step X M s s' c a → Always X M (k a) s' Q

theorem always_pure {a : α} {s Q} : Always X M (pure a) s Q ↔ Q a s := Iff.rfl

theorem always_call {c : G.Call} {f : Call.Ans G c → Prog G.Call (Call.Ans G) α} {s Q} :
    Always X M (call c >>= f) s Q ↔ ∀ a s', Step X M s s' c a → Always X M (f a) s' Q := Iff.rfl

theorem Always.bind {p : Prog G.Call (Call.Ans G) α} {f : α → Prog G.Call (Call.Ans G) β} {s Q}
    (h : Always X M p s fun a s' => Always X M (f a) s' Q) : Always X M (p >>= f) s Q := by
  induction p generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih => exact fun a s' e => ih a (h a s' e)

theorem Always.mono {p : Prog G.Call (Call.Ans G) α} {s} {Q Q' : α → G.Func × Tb G → Prop} (h : Always X M p s Q)
    (k : ∀ a s', Q a s' → Q' a s') : Always X M p s Q' := by
  induction p generalizing s with
  | ret a => exact k _ _ h
  | draw l f ih => exact fun b => ih b (h b)
  | ask c f ih => exact fun a s' e => ih a (h a s' e)

/-- A property that all calls outside `o` keep holds after a program with no call in `o`. -/
theorem always_inv {o : G.Call → Bool} {J : G.Func → Prop} (k : ∀ c a s s', o c = false → J s.1 → Step X M s s' c a → J s'.1)
    {p : Prog G.Call (Call.Ans G) α} (hp : p.Calls o 0) {s} (hs : J s.1) : Always X M p s fun _ s' => J s'.1 := by
  induction p generalizing s with
  | ret a => exact hs
  | draw l f ih => exact fun b => ih b (hp b) hs
  | ask c f ih =>
    have z : o c = false := by simpa using hp.1
    exact fun a s' e => ih a (by simpa [z] using hp.2 a) (k c a s s' z hs e)

theorem acts_moves (p : G.Acts α) {s₀ s} (h : Moves X M s₀ s) :
    ∀ r ∈ (lawWith (host X M) (acts p) s).support, Moves X M s₀ r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
  | draw l k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b h r hr
  | ask c k ih =>
    intro r hr
    obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih a.1 (h.step (step _ _ a ha).1 (step _ _ a ha).2) r hr

theorem front_step (S : Use G) (c : G.Call) (σ : S.σ) (s : G.Func × Tb G) :
    ∀ r ∈ (lawWith (host X M) (frontWith S c σ) s).support, Step X M s r.2 c r.1.1 := by
  have pure_user : ∀ (c : G.User) (a : User.Ans G c), user X c s.1 = pure (a, s.1) →
      ∀ r ∈ (lawWith (host X M) (call (Sum.inl c)) s).support, r = (a, s) := fun c a e r hr => by
    rw [lawWith_call] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    dsimp only at hy
    rw [e] at hy
    obtain rfl := mem_lawWith_pure.1 hy
    rfl
  have give : ∀ i n y, ∀ r ∈ (lawWith (host X M) (call (Sum.inl (User.give i n y))) s).support,
      r.2 = ({ s.1 with entry := put s.1.entry i n (some y) }, s.2) := fun i n y r hr => by
    rw [lawWith_call] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain rfl := mem_lawWith_pure.1 hy
    rfl
  intro r hr
  cases c with
  | hash z => exact acts_moves _ .refl r hr
  | fix k => exact acts_moves _ .refl r hr
  | aside i n p y => exact acts_moves _ .refl r hr
  | verdict i n y => exact acts_moves _ .refl r hr
  | store k l v y => obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hr; rw [lawWith_call] at ha; exact step (.inl (.store k l v y)) s a ha
  | draw i => obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hr; rw [lawWith_call] at ha; exact step (.inl (.draw i)) s a ha
  | result i n =>
    obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hr
    obtain rfl := pure_user (.result i n) (outcome (s.1.stand i n)) (by simp only [user]; cases s.1.stand i n <;> rfl) a ha
    exact ⟨rfl, rfl⟩
  | peek i n late =>
    obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hr
    obtain rfl := pure_user (.peek i n late) (peeked s.1 i n late) rfl a ha
    exact ⟨rfl, rfl⟩
  | join i n y entry =>
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    exact acts_moves _ (give _ _ _ a ha ▸ .refl) r hr
  | reply i n e entry =>
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    exact acts_moves _ (give _ _ _ a ha ▸ .refl) r hr
  | start i x priv =>
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    rw [lawWith_call] at ha
    have st := step (.inl (.start i x priv)) s a ha
    refine ⟨a.1, a.2, st.1, st.2, ?_⟩
    clear st
    obtain ⟨_ | ⟨rid, n⟩, u⟩ := a
    · obtain rfl := mem_lawWith_pure.1 hr; exact ⟨.refl, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 hr
      exact ⟨acts_moves _ .refl b hb, rfl⟩

theorem Always.support (S : Use G) {p : Prog G.Call (Call.Ans G) α} {s Q} (h : Always X M p s Q) (σ : S.σ) :
    ∀ r ∈ (lawWith (under (host X M) (frontWith S)) p (σ, s)).support, Q r.1 r.2.2 := by
  induction p generalizing s σ with
  | ret a => intro r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
  | draw l k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b) σ r hr
  | ask c k ih =>
    intro r hr
    obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
    exact ih _ (h _ _ (front_step S c σ s b hb)) _ r hr

theorem never {A : Prog G.Call (Call.Ans G) Prop} (h : ∀ t, Always X M A (first t, fun _ => none) fun a _ => ¬ a) (S : Use G) :
    (idealWith X M S).law A True = 0 := by
  rw [Env.law_true]
  refine le_antisymm (mean_le _ fun u hu => mean_le _ fun r hr => (ind_neg ?_).le) zero_le
  obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
  obtain ⟨t, rfl⟩ := mem_start hs
  exact (h t).support S _ r hr

end SeedEngine.Witness
