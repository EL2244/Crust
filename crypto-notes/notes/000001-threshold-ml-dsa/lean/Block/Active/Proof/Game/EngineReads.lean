import Block.Active.Proof.Game.Board
/-! # A message in the engine reads few streams and calls no oracle -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire
open MoulinUnaided.EngineWire
open Common Common.Channels MoulinBlock.Engine Classical Finset Function
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G}

section
variable {Q Q' σ ι : Type} {R : Q → Type} {R' : Q' → Type} {w : Q → ℕ} {a b : ℕ}
/-- On every path the weights of the calls sum to `m` at most. -/
def Costs (w : Q → ℕ) : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw _ k, m => ∀ b, Costs w (k b) m
  | .ask x k, m => w x ≤ m ∧ ∀ r, Costs w (k r) (m - w x)
theorem Costs.mono {p : Prog Q R α} (h : Costs w p a) (le : a ≤ b) : Costs w p b := by
  induction p generalizing a b with
  | ret => trivial
  | draw q k ih => exact fun x => ih x (h x) le
  | ask x k ih => exact ⟨h.1.trans le, fun r => ih r (h.2 r) (Nat.sub_le_sub_right le _)⟩
theorem Costs.bind {p : Prog Q R α} {f : α → Prog Q R β} {m} (h : Costs w p a) (h' : ∀ x, Costs w (f x) b) (le : a + b ≤ m) :
    Costs w (p >>= f) m := by
  induction p generalizing a m with
  | ret x => exact (h' x).mono (by omega)
  | draw q k ih => exact fun x => ih x (h x) le
  | ask x k ih => exact ⟨by have := h.1; omega, fun r => ih r (h.2 r) (by have := h.1; omega)⟩
theorem Costs.map {p : Prog Q R α} {f : α → β} (h : Costs w p a) : Costs w (f <$> p) a := h.bind (b := 0) (fun _ => trivial) le_rfl
theorem Costs.ite {c : Prop} {i : Decidable c} {p q : Prog Q R α} (h : c → Costs w p a) (h' : Costs w q a) : Costs w (@ite _ c i p q) a := by
  cases i; exacts [h', h ‹_›]
theorem Costs.mapM {f : ι → Prog Q R β} (h : ∀ x, Costs w (f x) a) (l : List ι) : Costs w (l.mapM f) (l.length * a) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [List.mapM_cons]
    exact (h x).bind (fun _ => ih.bind (b := 0) (fun _ => trivial) le_rfl) (by simp [add_mul, add_comm])
theorem Costs.serve {o : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, (h x s).Calls o (w x)) {p : Prog Q R α}
    (hp : Costs w p a) (s : σ) : (p.serve h s).Calls o a := by
  induction p generalizing a s with
  | ret => trivial
  | draw q k ih => exact fun x => ih x (hp x) s
  | ask x k ih => exact (hh x s).bind_le (fun r => ih r.1 (hp.2 r.1) r.2) (by have := hp.1; omega)
theorem coins_calls {c : Q → Bool} {p : Coin.Prog Q R α} (h : MoulinUnaided.Joined.Cnt c p a) : (ofCoins p).Calls c a := by
  induction p generalizing a with
  | ret => trivial
  | coin n k ih => exact fun i => ih i (h i (PMF.mem_support_uniformOfFintype i))
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
end

/-- The streams that a primitive reads. -/
def streamsOf : Op F ⊕ Prim Γ → ℕ
  | .inr (.tag ..) | .inr (.test ..) | .inr (.encrypt ..) => 1 | .inr (.receive s ..) => #s.1.old | _ => 0
theorem peers_le {S T : Finset (MoulinBlock.Engine.Party G)} (i) (h : S ⊆ T) (hT : #T ≤ 256) : ((S.erase i).sort (· ≤ ·)).length * 1 ≤ 256 := by
  rw [length_sort, mul_one]; exact (card_le_card ((erase_subset ..).trans h)).trans hT
theorem costs_wire (L : Limits) (W₀) (x : Move F Γ) (w : Desk G) : Costs streamsOf (wire L W₀ x w) (1024 * (isMessage x).toNat) := by
  have o (x : Op F) : Costs streamsOf (op (Γ := Γ) x) 0 := ⟨le_rfl, fun _ => trivial⟩
  have pr (x : Prim Γ) {m} (h : streamsOf (F := F) (.inr x) ≤ m) : Costs streamsOf (prim (F := F) x) m := ⟨h, fun _ => trivial⟩
  have tests (i e) {d : Digest G} (hd : #(d.1.old ∪ d.1.new) ≤ 256) (x tags) : Costs streamsOf (tested (F := F) (Γ := Γ) i e d x tags) 256 := by
    unfold tested
    exact Costs.map ((Costs.mapM (a := 1) (fun j => by exact pr _ le_rfl) _).mono (peers_le _ (by cases e <;> simp [Echo.senders]) hd))
  have hears (i) {d : Digest G} (hd : #(d.1.old ∪ d.1.new) ≤ 256) (r sum tags e) :
      Costs streamsOf (hear (F := F) (Γ := Γ) i d r sum tags e) 512 := by
    have rc {k : MoulinBlock.Engine.Dealt → Code F Γ (Option (Value G × MoulinBlock.Engine.Dealt))} (hk : ∀ y, Costs streamsOf (k y) 0) :
        Costs streamsOf (prim (.receive (nameOf d) i sum) >>= k) 256 :=
      (pr _ ((card_le_card subset_union_left).trans hd)).bind hk le_rfl
    cases e with
    | none => trivial
    | some e =>
      refine (tests i e hd _ _).bind (b := 256) (fun ok => .ite (fun _ => .ite (fun _ => ?_) ?_) trivial) le_rfl
      · refine (pr _ (m := 0) le_rfl).bind (b := 256) (fun v => ?_) le_rfl
        cases v with
        | none => trivial
        | some v => exact .ite (fun _ => rc fun _ => trivial) trivial
      · exact .ite (fun _ => rc fun _ => trivial) trivial
  have emits (i) {d : Digest G} (hd : #(d.1.old ∪ d.1.new) ≤ 256) (m : Said G) : Costs streamsOf (emit (F := F) (Γ := Γ) i d m) 512 := by
    obtain ⟨body, _ | e, dealing⟩ := m
    · trivial
    have tail (x : List ℕ) {k : List Γ.Tag → Code F Γ (Message Γ)} (hk : ∀ y, Costs streamsOf (k y) 256) : Costs streamsOf
        ((((d.1.old ∪ d.1.new).erase i).sort (· ≤ ·)).mapM (fun j => prim (.tag e i j d x)) >>= k) 512 :=
      Costs.bind ((Costs.mapM (a := 1) (fun j => by exact pr _ le_rfl) _).mono (peers_le _ subset_rfl hd)) hk le_rfl
    have last {k : List MoulinBlock.Engine.Dealt → Code F Γ (Message Γ)} (hk : ∀ y, Costs streamsOf (k y) 0) : Costs streamsOf
        (((d.1.new.erase i).sort (· ≤ ·)).mapM (fun j => prim (.encrypt (nameOf d) i j (dealing j))) >>= k) 256 :=
      Costs.bind ((Costs.mapM (a := 1) (fun j => by exact pr _ le_rfl) _).mono (peers_le _ subset_union_right hd)) hk le_rfl
    refine .ite (fun _ => (pr _ (m := 0) le_rfl).map.bind (b := 512) (fun x => ?_) le_rfl) ?_
    all_goals exact tail _ fun _ => .ite (fun _ => last fun _ => trivial) trivial
  cases x with
  | base x => exact (o _).map
  | G x => exact (pr _ le_rfl).map
  | key n i j k => exact (pr _ le_rfl).map
  | start j t =>
    refine Costs.bind (p := op .look) (o _) (b := 0) (fun l => ?_) le_rfl
    generalize w.matrices L W₀ t = y
    cases y with
    | none => trivial
    | some W => exact .ite (fun _ => (o _).bind (b := 0) (fun m => by cases m <;> trivial) le_rfl) trivial
  | begin k ns =>
    refine Costs.bind (p := op .look) (o _) (b := 0) (fun l => ?_) (Nat.zero_le _)
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    · refine .ite (fun _ => Costs.bind (Costs.map (Costs.mapM (a := 0) (fun e => ?_) _)) (b := 0) (fun _ => trivial) le_rfl) trivial
      exact .ite (fun _ => (pr _ le_rfl).map) trivial
  | reply k r held sum tags =>
    refine Costs.bind (p := op .look) (o _) (b := 1024) (fun l => ?_) le_rfl
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    generalize w.nonces k = y
    rcases y with _ | ns
    · trivial
    refine .ite (fun h2 => (hears _ h2.2 ..).bind (b := 512) (fun y => ?_) le_rfl) trivial
    rcases y with _ | ⟨v, y⟩
    · trivial
    refine (o _).bind (b := 512) (fun m => ?_) le_rfl
    cases m with
    | none => trivial
    | some m => exact Costs.bind (emits _ (d := (d.1, _)) (by exact h2.2) _) (b := 0) (fun _ => by exact trivial) le_rfl
  | pass k v tags =>
    refine Costs.bind (p := op .look) (o _) (b := 256) (fun l => ?_) (show 0 + 256 ≤ 1024 * 1 by decide)
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    exact .ite (fun h1 => (tests _ _ h1 ..).bind (b := 0) (fun _ => .ite (fun _ => (o _).map) trivial) le_rfl) trivial
variable (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G)
theorem reads_ground (x : Op F ⊕ Prim Γ) (z : Held Γ) : (Named.ground ρ s (.inl x) z).Calls Sum.isRight (streamsOf x) := by
  have one (o : Option (MoulinBlock.Engine.Party G)) (k : Named Γ) (i j y) :
      ((stream k i j y).via fun y => (.ask (.inr (o, .inl y.2)) fun r => .ret r.1 : Named.Lines F Γ _)).Calls Sum.isRight 1 := by
    unfold stream; split_ifs
    exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  rcases x with x | x
  · exact Prog.Calls.map (Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0))
  · cases x with
    | toss x => exact Prog.Calls.map (Prog.Calls.serve (o := fun _ => false) (k := 0) (fun _ _ => by exact fun _ => trivial) (.none _ 0) _)
    | tag e i j d x => exact Prog.Calls.map (via_map .. ▸ Prog.Calls.map (one ..))
    | test e j i d x t => exact Prog.Calls.map (via_map .. ▸ Prog.Calls.map (one ..))
    | encrypt n i j m => exact Prog.Calls.map (via_map .. ▸ Prog.Calls.map (one ..))
    | receive n i sum =>
      refine Prog.Calls.map ?_
      simp only [primitives, via_map, via_list]
      exact Prog.Calls.map ((calls_mapM (a := 1) (fun j => Prog.Calls.map (one ..)) _).mono (by
        rw [length_sort, mul_one]; exact card_erase_le))
    | key => trivial
/-- A message reads 256 streams at most for each of the pad, the tests, the received points, the tags and the ciphertexts. -/
theorem reads_lines (y : Move F Γ ⊕ Small Γ) (w) :
    (Named.lines Φ ρ L s y w).Calls Sum.isRight (1280 * (Sum.elim isMessage (fun _ => false) y).toNat) := by
  have car (x : Move F Γ) (z) : (Named.carried ρ L s (.inl (.inl x)) z).Calls Sum.isRight (1024 * (isMessage x).toNat) := by
    refine Prog.Calls.map ?_
    rw [wiring, serve_via]
    exact Costs.serve (fun x h => by exact (reads_ground ρ s x h).bind_le (b := 0) (fun _ => by exact trivial) le_rfl) (costs_wire L _ x z.1) _
  have mv (x : Move F Γ) (z) : ((Named.pass x).serve (Named.carried ρ L s) z).Calls Sum.isRight (1024 * (isMessage x).toNat) :=
    (car x z).bind_le (b := 0) (fun _ => trivial) le_rfl
  have kept {γ : Type} (x : Move F Γ) (f : x.Reply → γ) (z) : (Prog.serve (Named.carried ρ L s) (f <$> Named.pass x) z).Calls Sum.isRight
      (1280 * (isMessage x).toNat) := by
    rw [Common.serve_map]; exact (mv x z).map.mono (Nat.mul_le_mul_right _ (by decide))
  refine Prog.Calls.map ?_
  rcases y with y | y
  swap; · exact fun _ => trivial
  cases y with
  | reply c r held sum tags =>
    simp only [Named.padding]
    split
    swap; · exact kept ..
    split_ifs with h
    swap; · exact kept ..
    rw [serve_seq]
    refine Prog.Calls.bind_le (a := 256) (b := 1024) ?_ (fun z => ?_) le_rfl
    · refine (Costs.serve (w := Sum.elim (fun _ => 1024) fun _ => 1) (fun x z => ?_) (Costs.map (Costs.mapM (a := 1) (fun j => Costs.map ?_) _)) _).mono
        (peers_le _ subset_union_left h.2.2)
      · rcases x with (x | x) | x
        · exact (car x z).mono (Nat.mul_le_mul_left 1024 (Bool.toNat_le _))
        · exact fun _ => trivial
        · exact ⟨le_rfl, fun _ => trivial⟩
      · split_ifs
        exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
    · rw [Common.serve_map]; exact (mv ..).map
  | _ => exact kept ..
/-- Moves other than those of the later game make no marked call there. -/
theorem quiet_lines {e : Top F → Bool} (hd : ∀ x l, e (.draw x l) = false) (he : ∀ v x, e (.enter v x) = false)
    {y : Move F Γ ⊕ Small Γ} (hy : ∀ x, y ≠ .inl (.base x)) (w) : (Named.lines Φ ρ L s y w).Calls (Sum.elim e fun _ => false) 0 := by
  let o : Move F Γ ⊕ Small Γ → Bool | .inl (.base _) => true | _ => false
  have := Apart.calls_padding Φ (o := o) (fun _ _ _ _ _ _ => rfl) y w.1
  rw [show (o y).toNat = 0 by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact absurd rfl (hy _)] at this
  refine Prog.Calls.map (Prog.Calls.serve (k := 1) (m := 0) (fun x z => ?_) this _)
  rcases x with x | x
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  refine Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun x h => ?_) (Join.calls_wiring L (b := fun _ => true) (t := false) s.W x z.1) _).mono ?_)
  · rcases x with (x | x) | x
    · rw [Named.ground]
      exact Prog.Calls.map (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩)
        (coins_calls (Join.cnt_parties ρ s hd he x h.1)))
    · refine Prog.Calls.mono (a := 0) ?_ (Nat.zero_le _)
      cases x with
      | toss x => exact Prog.Calls.map (Prog.Calls.serve (o := fun _ => false) (k := 0) (fun _ _ => by exact fun _ => trivial) (.none _ 0) _)
      | _ => exact Prog.Calls.map (Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0))
    · exact fun _ => trivial
  · rcases x with (_ | _ | _ | _ | _ | _ | _) | _ <;> exact le_rfl
end MoulinBlock.EngineWire
