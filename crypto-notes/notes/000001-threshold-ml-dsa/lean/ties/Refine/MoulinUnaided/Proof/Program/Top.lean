import Refine.MoulinUnaided.Proof.Program.Batch
import Refine.MoulinUnaided.Proof.Program.Keygen
import Refine.MoulinUnaided.Proof.Program.Reshare
import Refine.MoulinUnaided.Proof.Program.Begin
/-! # The claims on the three programs -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)
open _root_.Moulin.Engine (Form Var)

variable {k : Kind} {h : Holder} {L : layout.Layout} {p : program.Program} {c : ℕ} {σ : ℕ → Fp}
  {cells : Fin 192 → Moulin.Engine.Cell → Fp}
/-- The view of a run from the slots that the engine opened and the coin, with nothing shown yet. -/
def view₀ (k : Kind) (r : Moulin.Proof.Row) (cells : Fin 192 → Moulin.Engine.Cell → Fp) (g : Moulin.Engine.Coin) : View :=
  ⟨k, r, fun s => Function.uncurry cells ((placing k).at k (.sign s)), fun l p => g l (spotNo p), 0⟩
theorem mem_shownSlots {x} : x ∈ shownSlots k ↔ ∃ s, s.Uses k ∧ (placing k).at k (.sign s) = x := by
  unfold shownSlots
  rw [List.mem_filter, decide_eq_true_iff]
  exact and_iff_right (List.pair_mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩)
theorem shown_few : (shownOf k).length ≤ 192 * 16384 := by
  rw [shownOf, List.length_map]
  exact (List.length_filter_le ..).trans_eq ((List.length_product _ _).trans (by rw [List.length_finRange, List.length_finRange]))
attribute [local irreducible] shownSlots
theorem inside_shown (hk : k.Valid) {x} (hx : x ∈ shownSlots k) : Inside k (.inr x) := by
  obtain ⟨s, hs, rfl⟩ := mem_shownSlots.1 hx
  exact (place_at hk (x := .sign s) ⟨hs, hs⟩).2
theorem seen_first (hk : k.Valid) (r g) : Seen (view₀ k r cells g) 4 0 [first k cells] := by
  have len : (first k cells).length = (shownOf k).length := by simp only [first, shownOf, List.length_map]
  refine ⟨⟨?_, fun x hx => ?_, fun j l e => ?_, fun _ _ => rfl⟩, rfl, ?_, fun x hx => ?_, fun h => absurd h (lt_irrefl _)⟩
  · rw [before_low le_rfl, List.flatten_singleton, List.length_map]; exact len
  · have mem : (placing k).at k (.sign x) ∈ shownSlots k := mem_shownSlots.2 ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem mem
    refine ⟨i, by rw [shownOf, List.getElem?_map]; exact congrArg _ hi, ?_⟩
    rw [List.flatten_singleton, first, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, hi]
    rfl
  · rw [before_low le_rfl] at e; cases e
  · rw [before_low le_rfl, List.flatten_singleton, first, List.map_map, List.map_nil, List.append_nil, shownOf, List.map_map]
    exact List.map_congr_left fun x _ => evF_one _
  · rw [List.flatten_singleton] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact supp_one (inside_shown hk hy)
/-- The views and values that fit what the engine opened, for any coin. -/
abbrev Fits₀ (k : Kind) (h : Holder) (r : Moulin.Proof.Row) (cells : Fin 192 → Moulin.Engine.Cell → Fp)
    (x : Moulin.Engine.Coin × (Lab → Fp) × (ℕ → Fp)) : Prop :=
  Fit (view₀ k r cells x.1) (baseOf k h) ([first k cells].flatten.map (·.2)) x.2
theorem fits₀ (hk : k.Valid) (h r cells g) : Fits₀ k h r cells (g, 0, fun i => ([first k cells].flatten.map (·.2)).getD i 0) :=
  (seen_first hk r g).now.fit hk (by cases k <;> simp [view₀, Kind.last])

theorem forall₂_mem {α β : Type} {A B : α → β → Prop} {l l'} (h : List.Forall₂ A l l') (e : ∀ a, ∀ b ∈ l', A a b → B a b) :
    List.Forall₂ B l l' := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (e _ _ (List.mem_cons_self ..) a) (ih fun x y hy => e x y (List.mem_cons_of_mem _ hy))
theorem attempts_eq {nb : ℕ} (h8 : nb ≤ 8) :
    ((List.finRange 8).product (List.finRange 4)).filter (fun a => a.1.val < nb) = (List.range (4 * nb)).map tn := by
  interval_cases nb <;> decide

variable [Ext]
theorem products_taken (hk : k.Valid) (a : Began k h L σ c p) (hL : LayoutIs L k.cts k.pairs (shownOf k)) (hc : c ≤ 2 ^ 24)
    {shares opened} (hp : Products k h shares opened cells) (r) :
    p.take_products shares opened ⦃ p' => p'.layout = L ∧ ∀ x, Fits₀ k h r cells x →
      St ((view₀ k r cells x.1).re x.2.1) ⟨x.2.2, baseOf k h⟩ p' [] 0 (2 ^ 27) ∧ Later ⟨x.2.2, baseOf k h⟩ p p' ⦄ := by
  have hL' := a.layout ▸ hL
  have few := shown_few (k := k)
  have sz := a.size
  have key (x) (hx : Fits₀ k h r cells x) := take_products_spec (a.fresh.vals (v' := x.2.2)) hL' (shares := shares) (opened := opened)
    (σ' := baseOf k h) (fun w hw => a.same w (hw.imp_right fun e => e.trans hL'.one)) ?_ ?_ (by unfold Room; omega)
  · refine spec_mono (spec_all (fits₀ hk h r cells 0) key) fun p' hp' => ⟨?_, fun x hx => ?_⟩
    · exact (hp' _ (fits₀ hk h r cells 0)).2.1.layout.trans a.layout
    obtain ⟨g, l, o, v, -, u, z⟩ := hp' x hx
    exact ⟨⟨g, l.layout ▸ hL', o.trans (List.append_nil _).symm, fun b hb => absurd hb (u b), v, by omega⟩,
      Later.run (R := ⟨x.2.2, σ⟩) rfl l⟩
  · rw [a.holds]
    rcases h with ⟨τ, least⟩ | _
    · have f := Spans.fps hk hp.2 le_rfl
      rw [show 16384 * (k.cts + k.pairs.length) - 16384 * k.cts = 16384 * k.pairs.length by omega] at f
      exact ⟨f.1, fun i hi => (f.2 i hi).congr (if_pos (by unfold oneOf; omega)).symm⟩
    · rfl
  · have f := words_iff.1 hp.1
    have e : [first k cells].flatten.map (·.2) = (shownSlots k).map fun x => cells x.1 x.2 := by
      rw [List.flatten_singleton, first, List.map_map]; rfl
    have hist := hx.hist
    rw [e] at hist
    rw [List.length_map] at f hist
    rw [shownOf, List.length_map]
    exact ⟨f.1, fun i hi => (f.2 i hi).congr (hist i hi).symm⟩

theorem batch : Batch := fun G nb n params r h1 h8 hn hr => by
  have hk : (Kind.batch nb).Valid := ⟨h1, h8⟩
  obtain ⟨Inv, H⟩ := batch_staged
  refine spec_mono (placement_batch h1 h8 hn) fun pl hpl => ⟨answers hpl.layout hpl.laid, fun h fresh s => ?_⟩
  refine spec_mono (begin_spec hk hpl.layout (hpl.laid.attempts.trans_le (by simp only [Kind.blocks]; omega)) s)
    fun p ⟨σ, b⟩ => ⟨b.layout, fun shares opened cells g hp => ?_⟩
  refine spec_mono (products_taken hk b hpl.layout (by norm_num) hp r) fun p' ⟨lay, st⟩ => ?_
  have f₀ := fits₀ hk h r cells g
  refine spec_mono (spec_all (P := fun x => Fits₀ _ h r cells (g, x)) f₀ fun x hx =>
    (H _ _ nb h.least hx.told rfl (baseOf_one h)).1 pl p' params hpl hr (st _ hx).1) fun ⟨y, q⟩ hy => ?_
  rcases y with s | e
  swap
  · exact ⟨(hy _ f₀).1, if_neg (hy _ f₀).2⟩
  dsimp only
  rw [show rounds (.batch nb) G r cells g = _ from if_pos (hy _ f₀).1]
  refine ⟨nofun, ?_⟩
  have := follows (V₀ := view₀ (.batch nb) r cells g) (G := G) hk h (why := fun _ => .OpenedValue)
    (whyV := fun _ _ => .OpenedValue) (L := pl.layout) (Inv := Inv)
    (KeepsV := fun V R s p => batch.program.BatchProgram.keep s p ⦃ y => LoadedAt V R h.least y.loaded ∧
      List.Forall₂ (AttemptAt V R h.least) y.attempts.val ((List.range (4 * nb)).filter fun a => (V.taken (tn a)).isSome) ⦄)
    (Keeps := fun s p o => p.layout = pl.layout ∧ batch.program.BatchProgram.keep s p ⦃ y => LoadedAs h o y.loaded ∧
      List.Forall₂ (AttemptAs h o) y.attempts.val (((List.finRange 8).product (List.finRange 4)).filter fun a =>
        a.1.val < nb ∧ (takenBy (told o) a).isSome) ⦄)
    (fun s vals T => (H _ _ nb h.least T rfl (baseOf_one h)).2) (fun _ _ _ _ _ _ => rfl) (fun s vals t p l kp => ⟨l, ?_⟩)
    8 4 0 _ s q rfl le_rfl (seen_first hk r g) (fun x hx => ⟨(hy x hx).2.1, (hy x hx).2.2.1⟩) (fun h => absurd h (lt_irrefl _))
    ((hy _ f₀).2.2.2.trans lay)
  · rwa [if_pos ⟨nofun, nofun⟩] at this
  set V := (view₀ (.batch nb) r cells g).re s
  refine spec_mono kp fun y ⟨ld, at'⟩ => ⟨loaded_as (V := V) hk nofun ld, ?_⟩
  rw [told_outs (V := V), show (fun a : Fin 8 × Fin 4 => decide (a.1.val < nb ∧ (takenBy V.sh a).isSome)) =
    fun a => (takenBy V.sh a).isSome && decide (a.1.val < nb) by funext a; simp [Bool.and_comm], ← List.filter_filter,
    attempts_eq h8, List.filter_map, List.forall₂_map_right_iff]
  refine forall₂_mem at' fun x a ha ⟨e, d, t, c, v⟩ => ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := List.mem_range.1 (List.mem_of_mem_filter ha)
    exact e.trans (Ord.tn_no (by omega)).symm
  · exact stores_as (V := V) d hk (fun r => by rw [ofNat_val]) fun _ => nofun
  · exact stores_as (V := V) t hk (fun _ => rfl) fun _ => nofun
  · exact stores_as (V := V) c hk (fun _ => rfl) fun _ => nofun
  · exact stores_as (V := V) v hk (fun r => by rw [ofNat_val]) fun _ => nofun

theorem keygen : Keygen := fun G params r hr => by
  have hk : Kind.keygen.Valid := trivial
  obtain ⟨Inv, H⟩ := keygen_staged
  refine spec_mono placement_keygen fun pl hpl => ⟨answers hpl.layout hpl.laid, fun h fresh s => ?_⟩
  refine spec_mono (begin_spec hk hpl.layout (hpl.laid.attempts.trans_le (by simp only [Kind.blocks]; omega)) s)
    fun p ⟨σ, b⟩ => ⟨b.layout, ?_⟩
  refine may_deal (P := fun q => ∃ c ≤ 2 ^ 24, Began .keygen h pl.layout σ c q) ⟨_, by norm_num, b⟩ ?_ ?_
  · let V := view₀ .keygen r 0 0
    have one {q c} (a : Began .keygen h pl.layout σ c q) : oneAt q = oneOf V.k := (a.layout ▸ hpl.layout).one
    have sz := b.size
    refine spec_bind (dealt_masks_spec (V := V) hk hpl b.fresh.good (one b) rfl (by unfold Room; omega)) fun ⟨u, q⟩ ⟨l, hu⟩ => ?_
    have b' := b.listed l
    have sz' : size q ≤ _ := b'.size
    refine spec_bind (sum_masks_spec (V := V) hk hpl b'.fresh.good (one b') (.inl rfl) (by unfold Room; omega))
      fun ⟨v, q'⟩ ⟨l', hv⟩ => ?_
    refine spec_mono (dealt_spec (V := V) hk (b'.listed l') hpl.layout (by norm_num) (hu.mono l'.quiet.toLater) hv) fun y ⟨d, e, _⟩ =>
      ⟨d, e.layout.trans b.layout.symm, _, by norm_num, e⟩
  rintro p ⟨c, hc, b⟩ shares opened cells hp
  refine spec_mono (products_taken hk b hpl.layout hc hp r) fun p' ⟨lay, st⟩ => ?_
  have f₀ := fits₀ hk h r cells
  refine spec_mono (spec_all (P := Fits₀ _ h r cells) (f₀ 0) fun x hx =>
    (H _ _ h.least hx.told rfl (baseOf_one h)).1 pl p' params hpl hr (st _ hx).1) fun ⟨y, q⟩ hy => ?_
  rcases y with s | e
  swap
  · exact ⟨(hy _ (f₀ 0)).1, fun g => if_neg (hy _ (f₀ g)).2⟩
  refine ⟨fun g => by rw [show rounds .keygen G r cells g = _ from if_pos (hy _ (f₀ g)).1]; nofun, fun toss =>
    ⟨(H _ _ h.least (f₀ 0).told rfl (baseOf_one h)).2.1 s q toss (hy _ (f₀ 0)).2.2.1, fun g ht => ?_⟩⟩
  rw [show rounds .keygen G r cells g = _ from if_pos (hy _ (f₀ g)).1]
  have := follows (V₀ := view₀ .keygen r cells g) (G := G) hk h (why := keygenAbort) (L := pl.layout) (Inv := Inv)
    (KeepsV := fun V R s p => keygen.program.KeygenProgram.keep s p ⦃ y =>
      Stores y.conversion h.least (rowsAt V R 7 1283 fun r => .tie (.ofNat _ r)) ∧
      Stores y.seed h.least (rowsAt V R 4 3 fun r => .omega (.ofNat _ r)) ∧
      Stores y.test_bits h.least (rowsAt V R 1 2 fun _ => .bits) ∧
      Stores y.t h.least (rowsAt V R 512 8 fun r => .tz (.ofNat _ (r / 2), .ofNat _ r)) ∧
      Fps y.shift.val 5895 fun i => V.sh (.Δ (spotAt (.ofNat _ i))) ⦄)
    (whyV := fun V n => if n = 10 ∧ ∀ c, V.sh (.good (.key c)) = 0 ∨ V.sh (.good (.key c)) = 1 then .FewCandidates else .OpenedValue)
    (Keeps := fun s p o => p.layout = pl.layout ∧ keygen.program.KeygenProgram.keep s p ⦃ y =>
      Stores y.conversion h.least (rowsOf h o 1283 .tie) ∧ Stores y.seed h.least (rowsOf h o 3 .omega) ∧
      Stores y.test_bits h.least (rowsOf h o 2 fun _ : Fin 1 => .bits) ∧
      Stores y.t h.least (rowsOf h o 8 fun i : Fin (256 * 2) => .tz (i.divNat, i.modNat)) ∧
      Below P y.shift.val fun i => told o (.Δ (spotAt i)) ⦄)
    (fun s vals T => (H _ _ h.least T rfl (baseOf_one h)).2.2 toss g ht rfl) (fun n s seen h4 a _ => ?_)
    (fun s vals t p l kp => ⟨l, ?_⟩)
    14 4 0 _ s q rfl le_rfl (seen_first hk r g) (fun x hx => ⟨(hy (g, x) hx).2.1, (hy (g, x) hx).2.2.1⟩)
    (fun h => absurd h (lt_irrefl _)) ((hy _ (f₀ g)).2.2.2.trans lay)
  · rwa [if_pos ⟨nofun, nofun⟩] at this
  · have len := a.len
    refine if_congr (and_congr_right_iff.2 (fun e : n - 1 = 10 => ?_) |>.trans (and_congr_left' (by omega))) rfl rfl
    have last := a.last (by omega)
    rw [e] at last
    rw [← List.forall_mem_map (f := fun x : Form × Fp => x.2) (P := fun y => y = 0 ∨ y = 1), last]
    show _ ↔ ∀ y ∈ ((List.finRange 6).map fun c => Lab.good (.key c)).map s, _
    simp only [List.map_map, List.forall_mem_map, List.mem_finRange, true_imp_iff, Function.comp]
  set V := (view₀ .keygen r cells g).re s
  refine spec_mono kp fun y ⟨a, b, c, d, e⟩ => ⟨?_, ?_, ?_, ?_, e.below fun i => by rw [ofNat_val, told_outs (V := V)]⟩
  · exact stores_as (V := V) a hk (fun r => by rw [ofNat_val]) fun _ => nofun
  · exact stores_as (V := V) b hk (fun r => by rw [ofNat_val]) fun _ => nofun
  · exact stores_as (V := V) c hk (fun _ => rfl) fun _ => nofun
  · exact stores_as (V := V) d hk (fun i => congrArg _ (Prod.ext (Fin.ext (Nat.mod_eq_of_lt i.divNat.2)) rfl)) fun _ => nofun

theorem reshare : Reshare := fun G r => by
  have hk : Kind.reshare.Valid := trivial
  obtain ⟨Inv, H⟩ := reshare_staged
  refine spec_mono placement_reshare fun pl hpl => ⟨answers hpl.layout hpl.laid, fun h fresh s => ?_⟩
  refine spec_mono (begin_spec hk hpl.layout (hpl.laid.attempts.trans_le (by simp only [Kind.blocks]; omega)) s)
    fun p₀ ⟨σ, b₀⟩ => ?_
  have one {q c} (a : Began .reshare h pl.layout σ c q) : oneAt q = oneOf .reshare := (a.layout ▸ hpl.layout).one
  have sz₀ := b₀.size
  refine spec_mono (spec_all (P := fun V : View => V.k = .reshare) (i₀ := view₀ .reshare r 0 0) rfl fun V hV =>
    (H V hV).1 _ pl p₀ (hV ▸ hpl) b₀.fresh.good (hV ▸ one b₀) (by unfold Room; omega)) fun ⟨t, p⟩ new => ?_
  have b := b₀.listed (new (view₀ .reshare r 0 0) rfl).1
  refine ⟨b.layout, may_deal (P := fun q => ∃ c ≤ 2 ^ 24, Began .reshare h pl.layout σ c q ∧ Later ⟨0, σ⟩ p q)
    ⟨_, by norm_num, b, Later.refl _ _⟩ ?_ ?_⟩
  · let V := view₀ .reshare r 0 0
    have sz : size p ≤ _ := b.size
    refine spec_bind ((H V rfl).2.1 _ t p ((new V rfl).2 _) b.fresh.good (one b) (by unfold Room; omega)) fun ⟨u, q⟩ ⟨l, hu⟩ => ?_
    have b' := b.listed l
    have sz' : size q ≤ _ := b'.size
    refine spec_bind (sum_masks_spec (V := V) hk hpl b'.fresh.good (one b') (.inr rfl) (by unfold Room; omega))
      fun ⟨v, q'⟩ ⟨l', hv⟩ => ?_
    refine spec_mono (dealt_spec (V := V) hk (b'.listed l') hpl.layout (by norm_num) (hu.mono l'.quiet.toLater) hv)
      fun y ⟨d, e, z⟩ => ⟨d, e.layout.trans b.layout.symm, _, by norm_num, e, l.quiet.toLater.trans (l'.quiet.toLater.trans z)⟩
  rintro q ⟨c, hc, b', later⟩ shares opened cells hp
  refine spec_mono (products_taken hk b' hpl.layout hc hp r) fun p' ⟨lay, st⟩ toss => ?_
  have f₀ := fits₀ hk h r cells
  have on {x} (hx : Fits₀ .reshare h r cells x) : Later ⟨x.2.2, baseOf .reshare h⟩ p p' :=
    (later.fresh b.fresh.nodes b'.fresh.nodes).trans (st x hx).2
  refine ⟨fun short => ?_, fun g ht => ?_⟩
  · have s := (st _ (f₀ 0)).1
    exact (H _ rfl).2.2.1 _ t p p' toss ((new _ rfl).2 _) (on (f₀ 0)) s.good s.oneAt (s.room (by norm_num)) short
  have sq : (view₀ .reshare r cells g).Squares := fun s hs => (MoulinUnaided.Proof.Placing.hand_none (x := .inl s) (by cases s <;> first | exact hs | exact nomatch hs)).elim
  rw [show rounds .reshare G r cells g = _ from if_pos sq]
  have := follows (V₀ := view₀ .reshare r cells g) (G := G) hk h (why := fun _ => .OpenedValue) (whyV := fun _ _ => .OpenedValue)
    (L := pl.layout) (Inv := Inv)
    (KeepsV := fun V R s p => reshare.program.ReshareProgram.keep s p ⦃ y =>
      Stores y.conversion h.least (rowsAt V R 7 1283 fun r => .tie (.ofNat _ r)) ∧
      Stores y.seed h.least (rowsAt V R 4 3 fun r => .omega (.ofNat _ r)) ∧ LoadedAt V R h.least y.loaded ⦄)
    (Keeps := fun s p o => p.layout = pl.layout ∧ reshare.program.ReshareProgram.keep s p ⦃ y =>
      Stores y.conversion h.least (rowsOf h o 1283 .tie) ∧ Stores y.seed h.least (rowsOf h o 3 .omega) ∧ LoadedAs h o y.loaded ⦄)
    (fun s vals T => (H _ rfl).2.2.2 _ h.least toss g T (baseOf_one h) ht rfl) (fun _ _ _ _ _ _ => rfl)
    (fun s vals t p l kp => ⟨l, ?_⟩) 2 4 0 _ t p' rfl le_rfl (seen_first hk r g)
    (fun x hx => ⟨(st (g, x) hx).1.weaken (by norm_num),
      ((H _ rfl).2.2.2 _ h.least toss g hx.told (baseOf_one h) ht rfl).mono _ _ _ _ ((new _ rfl).2 _) (on (x := (g, x)) hx)⟩)
    (fun h => absurd h (lt_irrefl _)) lay
  · rwa [if_pos ⟨nofun, nofun⟩] at this
  set V := (view₀ .reshare r cells g).re s
  refine spec_mono kp fun y ⟨a, b, c⟩ => ⟨?_, ?_, loaded_as (V := V) hk nofun c⟩
  · exact stores_as (V := V) a hk (fun r => by rw [ofNat_val]) fun _ => nofun
  · exact stores_as (V := V) b hk (fun r => by rw [ofNat_val]) fun _ => nofun
end Refine.MoulinUnaided.Prog
