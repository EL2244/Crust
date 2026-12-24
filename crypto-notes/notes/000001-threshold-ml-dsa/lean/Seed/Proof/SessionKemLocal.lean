import Seed.Proof.SessionPath
/-! # A round reads the KEM, the secrets and the tables H(key; ·) and H(stream; ·) at a few places alone -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session
open Classical Finset Seed.Uq
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {τ : Types}

/-- Another KEM, other secrets and other tables. -/
structure Other (p : Setup F S U V P) (τ : Types) where
  kem : Kem τ.Sd τ.Cn τ.EK τ.DK τ.Ct τ.Key
  longKey : P → τ.EK
  own : τ.Key
  seed : τ.Sd
  dealCoins : τ.Run → F → τ.Cn
  fileCoins : τ.Run → F → τ.Cn
  key : τ.Run → V → F → F → τ.Key → τ.K
  stream : τ.Run → F → F → τ.Key → Point p τ
def Plan.other (q : Plan p τ) (o : Other p τ) : Plan p τ := { q with kem := o.kem, longKey := o.longKey }
def Env.other (e : Env p τ) (o : Other p τ) : Env p τ := { e with
  own := o.own, seed := o.seed, dealCoins := o.dealCoins, fileCoins := o.fileCoins, key := o.key, stream := o.stream }
/-- The join list that a member reads from the joins x. -/
def listIn (s : S) (x : Inbox p τ) : Joins (F := F) τ := fun j => match x j with
  | some (.join ek vk, _) => if j ∈ p.committee s then some (ek, vk) else none | _ => none

variable (q : Plan p τ) (e : Env p τ) (o : Other p τ) (m : Member p τ) (x : Inbox p τ)
/-- Both sides read alike in a round on the posts x under the join list J. -/
structure Near (J : Joins (F := F) τ) : Prop where
  own : ∀ v, o.key (q.run e.s J) v e.me 0 o.own = e.key (q.run e.s J) v e.me 0 e.own
  deal : ∀ j y, J j = some y →
    (o.kem.encaps y.1 (o.dealCoins (q.run e.s J) j)).1 = (q.kem.encaps y.1 (e.dealCoins (q.run e.s J) j)).1 ∧
    o.stream (q.run e.s J) e.me j (o.kem.encaps y.1 (o.dealCoins (q.run e.s J) j)).2 =
      e.stream (q.run e.s J) e.me j (q.kem.encaps y.1 (e.dealCoins (q.run e.s J) j)).2
  recv : ∀ i ∈ p.committee e.s, ∀ b y c, x i = some (b, some y, c) →
    o.stream (q.run e.s J) i e.me (o.kem.decaps (o.kem.keygen o.seed).2 y.1) =
      e.stream (q.run e.s J) i e.me (q.kem.decaps (q.kem.keygen e.seed).2 y.1)
  reopen : ∀ i ∈ p.committee e.s, ∀ y a j r k, x i = some (.answer y, a) → y j = some r → J j = some k →
    (o.kem.encaps k.1 r.1).1 = (q.kem.encaps k.1 r.1).1 ∧
    o.stream (q.run e.s J) i j (o.kem.encaps k.1 r.1).2 = e.stream (q.run e.s J) i j (q.kem.encaps k.1 r.1).2
  file : ∀ j ∈ p.committee e.s, (o.kem.encaps (o.longKey (p.party e.s j)) (o.fileCoins (q.run e.s J) j)).1 =
      (q.kem.encaps (q.longKey (p.party e.s j)) (e.fileCoins (q.run e.s J) j)).1 ∧
    ∀ v, o.key (q.run e.s J) v j e.me (o.kem.encaps (o.longKey (p.party e.s j)) (o.fileCoins (q.run e.s J) j)).2 =
      e.key (q.run e.s J) v j e.me (q.kem.encaps (q.longKey (p.party e.s j)) (e.fileCoins (q.run e.s J) j)).2
/-- The round acts under the join list J. -/
def Uses (J : Joins (F := F) τ) : Prop :=
  if m.last = some .join then J = listIn e.s x ∧ p.T e.s ≤ #(dom (p := p) e.s J) ∧
    J e.me = some ((q.kem.keygen e.seed).1, e.vk) else m.last ≠ none ∧ J = m.joins

variable {q e o m x}
namespace Near
variable (h : Near q e o x m.joins)
include h
theorem streamTo (j : F) : streamTo (q.other o) (e.other o) m j = streamTo q e m j := by
  unfold Session.streamTo capsule
  cases hj : m.joins j with
  | none => rfl
  | some y => exact (h.deal j y hj).2
theorem sharing (y : F) : sharing (q.other o) (e.other o) m y = sharing q e m y := by
  have : pairs (q.other o) (e.other o) m e.me 0 o.own = pairs q e m e.me 0 e.own :=
    funext fun v => congrArg (e.pad (runOf q e m) v e.me 0) (h.own v)
  unfold Session.sharing
  simp only [h.streamTo]
  exact congrArg (fun a => through (nodes q e m e.me) (fun j => if j = 0 then
    ((a, e.part (runOf q e m)), e.blind (runOf q e m)) else Session.streamTo q e m j) y) this
theorem parts : parts (q.other o) (e.other o) m = parts q e m := by
  funext j
  unfold Session.parts capsule
  simp only [h.streamTo, h.sharing]
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  cases hj : m.joins j with
  | none => rfl
  | some y => exact congrArg (fun c => some (c, _)) (h.deal j y hj).1
theorem dealing : dealing (q.other o) (e.other o) m = dealing q e m := by
  simp only [Session.dealing, h.parts, h.sharing]
  rfl
omit h in
theorem checked {i j d κ κ' rest} (a : o.stream (runOf q e m) i j κ' = e.stream (runOf q e m) i j κ) :
    checked (q.other o) (e.other o) m i j d κ' rest = checked q e m i j d κ rest := by
  unfold Session.checked
  rw [← a]
  rfl
theorem receive (i : F) : receive (q.other o) (e.other o) m x i = receive q e m x i := by
  unfold Session.receive
  split
  · rename_i d part c hx
    by_cases h1 : i ∉ members e m
    · rw [if_pos h1, if_pos (show i ∉ members (e.other o) m from h1)]
    rw [if_neg h1, if_neg (show ¬ i ∉ members (e.other o) m from h1)]
    by_cases h2 : i = e.me
    · rw [if_pos h2, if_pos (show i = (e.other o).me from h2), h.sharing]
      rfl
    rw [if_neg h2, if_neg (show ¬ i = (e.other o).me from h2), show (e.other o).me = e.me from rfl,
      show (q.other o).part = q.part from rfl]
    cases hp : part.filter fun y => q.part (some y) = d.1 e.me with
    | none => rfl
    | some y =>
      obtain rfl := (Option.filter_eq_some_iff.1 hp).1
      exact congrArg (fun r : Option p.Row => some ((d, r), some r.isSome))
        (Near.checked (h.recv i (mem_filter.1 (not_not.1 h1)).1 _ y c hx))
  · rfl
theorem fileOf : fileOf (q.other o) (e.other o) m = fileOf q e m := by
  funext j
  unfold Session.fileOf
  refine ite_congr rfl (fun hj => ?_) fun _ => rfl
  obtain ⟨a, b⟩ := h.file j (mem_sdiff.1 hj.1).1
  exact congrArg some (Prod.ext a (congrArg (Session.column q e m j - ·)
    (funext fun v => congrArg (e.pad (runOf q e m) v j e.me) (b v))))
theorem settle : settle (q.other o) (e.other o) m = settle q e m := by
  have := fun c => Near.fileOf (m := { m with counted := c }) h
  simp only [Session.settle, this]
  rfl
theorem reopens {i j d} (hi : i ∈ p.committee e.s) :
    reopens (q.other o) (e.other o) m x i j d ↔ reopens q e m x i j d := by
  refine exists₅_congr fun y a c r k => and_congr_right fun hx => and_congr_right fun hy =>
    and_congr_right fun hk => ?_
  obtain ⟨b1, b2⟩ := h.reopen i hi y _ j r k hx hy hk
  exact and_congr (by rw [← b1]; rfl) (by rw [← Near.checked (q := q) (m := m) b2]; rfl)
end Near

theorem deal_near {c : Prop} [Decidable c] (h : c → Near q e o x m.joins) :
    (if c then some (m, .run (runOf q e m), .deal (dealing (q.other o) (e.other o) m),
      parts (q.other o) (e.other o) m, fun _ => none) else none : Out p τ) =
    if c then some (m, .run (runOf q e m), .deal (dealing q e m), parts q e m, fun _ => none) else none := by
  split_ifs with hc
  · rw [(h hc).dealing, (h hc).parts]
  · rfl
theorem round_near (hek : (o.kem.keygen o.seed).1 = (q.kem.keygen e.seed).1)
    (hh : ∀ i, (m.held i).isSome → i ∈ p.committee e.s) (h : ∀ J, Uses q e m x J → Near q e o x J)
    (hs : ∀ m' c y a, round q e m x = some (m', c, .answer y, a) → ∀ j, (y j).isSome →
      o.dealCoins (runOf q e m) j = e.dealCoins (runOf q e m) j) :
    round (q.other o) (e.other o) m x = round q e m x := by
  have near : m.last ≠ some .join → m.last ≠ none → Near q e o x m.joins := fun a b =>
    h _ (by rw [Uses, if_neg a]; exact ⟨b, rfl⟩)
  revert hs
  unfold round
  split <;> rename_i hl <;> intro hs
  · exact congrArg (fun k => plain { m with last := some .join } (.sid e.s) (.join k e.vk)) hek
  · unfold deal
    rw [show ((q.other o).kem.keygen (e.other o).seed).1 = _ from hek]
    exact deal_near (m := { m with last := some .deal, joins := listIn e.s x }) fun hc =>
      h _ (by rw [Uses, if_pos hl]; exact ⟨rfl, hc⟩)
  · have := (near (by simp [hl]) (by simp [hl])).receive
    simp only [state, this]
    rfl
  · have n := near (by simp [hl]) (by simp [hl])
    unfold answer at hs ⊢
    refine ite_congr rfl (fun _ => Near.settle (m := { m with tally := _ }) n) fun hc => ?_
    rw [if_neg hc] at hs
    refine congrArg (fun y => plain _ _ (.answer y)) (funext fun j => ite_congr rfl (fun hj => ?_) fun _ => rfl)
    have := hs _ _ _ _ rfl j
    rw [if_pos hj] at this
    change (Option.map (fun y => (e.dealCoins (runOf q e m) j, y.2)) (parts q e m j)).isSome → _ at this
    change Option.map (fun y => (o.dealCoins (runOf q e m) j, y.2)) (parts (q.other o) (e.other o) m j) =
      Option.map (fun y => (e.dealCoins (runOf q e m) j, y.2)) (parts q e m j)
    rw [n.parts]
    revert this
    cases parts q e m j with
    | none => exact fun _ => rfl
    | some y => exact fun a => congrArg (fun c => some (c, y.2)) (a rfl)
  · have n := near (by simp [hl]) (by simp [hl])
    have e' : (fun i => ((m.tally i).1, {j ∈ (m.tally i).2 |
        ¬ ∃ d ∈ m.held i, reopens (q.other o) (e.other o) m x i j d.1})) =
        fun i => ((m.tally i).1, {j ∈ (m.tally i).2 | ¬ ∃ d ∈ m.held i, reopens q e m x i j d.1}) := by
      funext i
      congr 1
      ext j
      simp only [mem_filter]
      exact and_congr_right fun _ => not_congr (exists_congr fun d => and_congr_right fun hd =>
        n.reopens (hh i (by rw [Option.mem_def.1 hd]; rfl)))
    unfold file
    rw [e']
    exact Near.settle (m := { m with tally := _ }) n
  all_goals rfl
end Seed.Session
