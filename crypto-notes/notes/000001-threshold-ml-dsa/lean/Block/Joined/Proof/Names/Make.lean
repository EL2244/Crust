import Block.Joined.Proof.Names.Play
/-! # The program of key generation, replayed on names -/
open Common
noncomputable section
namespace Block.Joined.Names
open Classical Finset Function MoulinUnaided.Box Block.Joined.Layout Shared.Games
open MoulinUnaided.Layout.Trail (nil takes shows)
variable {Ω : Type} {Z : States Ω} {V : View} {pre : Set Ω} {ω : Ω} {G : Setup}

theorem mirror_eq (hω : ω ∈ Aux Z V) (hk : V.k = .keygen) {c : ℕ} (hc : c < 2816) : Z.φ V.k ω (V.mirror c) =
    Z.φ V.k ω (whole (slots V.s) c) * Z.φ V.k ω (whole (slots V.s) (256 * (c / 256) + (255 - c % 256))) := by
  have e1 : (Fin.ofNat 11 (c / 256)).val = c / 256 := Nat.mod_eq_of_lt (by omega)
  have e2 : (Fin.ofNat 128 (min (c % 256) (255 - c % 256))).val = min (c % 256) (255 - c % 256) := Nat.mod_eq_of_lt (by omega)
  rw [View.mirror, twins_eq hω (shows_other (m := .left (.gm _ _)) hk nofun nofun) (shows_other (m := .right (.gm _ _)) hk nofun nofun)
    rfl, View.tiedTo, View.tiedTo, e1, e2]
  by_cases h : c % 256 ≤ 255 - c % 256
  · rw [min_eq_left h, Nat.div_add_mod]
  · rw [min_eq_right (by omega), show 256 * (c / 256) + (255 - (255 - c % 256)) = c by omega, mul_comm]
theorem turned_eq {n : ℕ} (v : Vec n Lin) (c : Fin (n * 256)) : turned v c = nth v (256 * (c / 256) + (255 - c % 256)) := by
  have h : 256 * (c.val / 256) + (255 - c.val % 256) < n * 256 := by omega
  rw [turned, nth, dif_pos h]
  refine congrArg v (Fin.ext ?_)
  simp only [finProdFinEquiv_apply_val, Fin.val_rev, Fin.coe_divNat, Fin.coe_modNat]
  omega
theorem goods_eq (f : Fin 6 → Num 22 Lin) :
    (List.ofFn fun c => if V.sh (.good (.key c)) = 1 then some (f c) else none).reduceOption = V.goods.map f := by
  rw [List.ofFn_eq_map, View.goods]
  induction List.finRange 6 with
  | nil => rfl
  | cons c l ih => by_cases h : V.sh (.good (.key c)) = 1 <;> simp [h, ih]
theorem plays_atMost (hp : pre ⊆ Aux Z V) (hk : V.k = .keygen) (x : Fin 2) (hx : ∀ ω ∈ pre, Sound (Z.φ V.k ω) (V.chosen x)) :
    Plays Z V pre ((V.chosen x).atMost (V.tested x) (V.cap x)) ∅ {.inr (.o x)} (V.passes x) (Trail.atMost V x) := by
  simp only [Trail.atMost, all_cons, all_nil]
  unfold Num.atMost
  refine Plays.last (plays_tellOne (V := V) (.o x)) ?_
  refine Plays.then (plays_less (c := .cap x 0) (fun _ h => hp h.1) hk fun ω hω => seg_start (hx ω hω.1) _) ?_
  exact Plays.done (plays_less (c := .cap x 1) (fun _ h => hp h.1) hk fun ω hω => seg_start (hx ω hω.1) _) rfl
def qmS (x : Fin (6 * 256) × Fin 20) : Sign := .qm x.1 x.2
def lateN : Set Key := kN (fun _ : Unit => .bits) ∪ (sN qmS ∪ kN .tz)
def lateT : Set (Sign ⊕ Lab) := {.inr (.o 0)} ∪ ({.inr (.o 1)} ∪ (sT qmS ∪ .range fun p => .inr (.Δ p)))
def tritN : Set Key := .range fun i : Trit => .inl (.source i)
def tritT : Set (Sign ⊕ Lab) := .range (.inr ∘ Lab.cube)
theorem plays_trits (hp : pre ⊆ Aux Z V) (hc : V.Cubes) (hk : V.k = .keygen) :
    Plays Z V pre (trits Trit) tritN tritT V.trit (Trail.trits V) := by
  simp only [Trail.trits, all_cons, all_nil]
  refine ((plays_fresh (fun i : Trit => .inl (.source i)) fun i j e => by simpa using e).bind (T' := tritT) (R' := ∅)
    ((plays_mul (fun i => prod (.sq i)) fun ω _ i => φ_prod Z (p := .sq i) ⟨hk, hk⟩ ω).then
      ((plays_mul V.cube fun ω hω i => ?_).then ?_)) (Set.disjoint_empty _)).mono (Set.union_empty _).le (Set.empty_union _)
  · have e := tied_eq (hp hω.1) (m := .tw i) (shows_other hk nofun nofun)
    have e' := φ_prod Z (k := V.k) (p := .tw i) ⟨hk, hk⟩ ω
    change Z.φ V.k ω (prod (.sq i)) = _ at e
    change _ = Z.φ V.k ω (cell (.tw i)) * Z.φ V.k ω (atom (.cell (.source i))) at e'
    change _ = Z.φ V.k ω (atom (.cell (.source i))) * Z.φ V.k ω (prod (.sq i))
    rw [View.cube, map_add, map_smul, smul_eq_mul, e, e']
    ring
  · exact (plays_labels Lab.cube).last (.need (fun i => (hc hk i).2) (plays_pure _))
def candN : Set Key := ⋃ c, sN (numS (.cand (.key c)))
def midN : Set Key := (.range fun l : Fin 3 => .inl (.mask (.key .tag RowId.tag.first l))) ∪ (candN ∪ lateN)
def makeN : Set Key := (.range fun p : Spot => .inl (.plain (.inl p))) ∪ (dealN .keygen ∪ (tritN ∪ (moveN ∪ midN)))
def makeT : Set (Sign ⊕ Lab) := dealT ∪ (tritT ∪ ((⋃ c, candT (.key c)) ∪ lateT))
theorem plays_making₀ (hG : G.Ok) (hp : pre ⊆ Aux Z V) (hq : V.Squares) (hg : V.Goods ∧ V.Cubes) (hk : V.k = .keygen) {ρ : ℕ}
    (hr : V.r = (G.cls ρ).row) : Plays Z V pre (keygen G ρ V.g) makeN makeT
      ⟨dealt G (G.t ρ) V, fun p => V.sh (.Δ p), moveFrom V.sh V.held, teeFrom V.sh V.held⟩ (Trail.making V (G.t ρ)) := by
  simp only [Trail.making, all_cons, all_nil]
  have hv : V.v = .of V.s V.gm := if_pos hk
  unfold keygen
  simp only [← hr]
  refine Plays.bind' (((plays_fresh (fun p : Spot => .inl (.plain (.inl p))) fun _ _ h => by simpa using h).eq
    (a' := fun p => V.base (.inl p)) (by unfold View.base; rw [hk]; rfl)).trail (by unfold View.base; rw [hk]; rfl)) ?_
    (by simp [tritN, dealN, moveN, midN, candN, lateN, kN, mN, sN, Kind.base, Set.disjoint_range_iff])
  refine Plays.bind (hk ▸ plays_dealing (hG.small ρ)) ?_
    (by simp [tritN, dealN, moveN, midN, candN, lateN, kN, mN, sN, Kind.base, Set.disjoint_range_iff])
  refine Plays.bind (plays_trits (fun _ h => hp h.1) hg.2 hk) ?_
    (by simp [tritN, moveN, midN, candN, lateN, kN, mN, sN, numS, qmS, Set.disjoint_range_iff])
  have ha : pre ∩ Tr Z V dealT ∩ Tr Z V tritT ⊆ Aux Z V := fun _ h => hp h.1.1
  generalize pre ∩ Tr Z V dealT ∩ Tr Z V tritT = p at ha
  have hm := plays_moving ha (.inl hk)
  rw [if_pos hk] at hm
  refine Plays.bind' hm ?_ (by simp [moveN, midN, candN, lateN, kN, mN, sN, Set.disjoint_range_iff])
  refine Plays.then (plays_pairing _ _ V.mirror (fun ω hω c => ?_) fun ω hω c => ?_) ?_
  · rw [mirror_eq (ha hω) hk (by omega), whole_low, turned_eq, Layout.whole, if_pos (by omega)]; rfl
  · rw [mirror_eq (ha hω) hk (by omega), whole_high, turned_eq, Layout.whole, if_neg (by omega),
      show 256 * ((1280 + c.val) / 256) + (255 - (1280 + c.val) % 256) - 1280 = 256 * (c.val / 256) + (255 - c.val % 256) by omega]
    rfl
  refine Plays.bind' ((plays_fresh (fun l : Fin 3 => .inl (.mask (.key .tag RowId.tag.first l))) fun _ _ h => by
    simpa using h).eq (a' := alpha .tag) rfl) ?_ (by simp [candN, lateN, kN, sN, Set.disjoint_range_iff])
  refine Plays.then (hv ▸ plays_tags ha) ?_
  refine Plays.bind (plays_each (fun c => plays_candidate ha (.key c) hk hq) fun c c' h => by
    simp [onFun, sN, numS, Set.disjoint_range_iff, h]) ?_ (by simp [candN, lateN, kN, sN, numS, qmS, Set.disjoint_range_iff])
  have hs : ∀ x, ∀ ω ∈ p ∩ Tr Z V (⋃ c, candT (.key c)), Sound (Z.φ V.k ω) (V.chosen x) := fun x ω hω =>
    sound_num (n := .cand (.key _)) (ha hω.1) hk hq fun y hy => hω.2 y (Set.mem_iUnion.2 ⟨_, .inl hy⟩)
  have hb : p ∩ Tr Z V (⋃ c, candT (.key c)) ⊆ Aux Z V := fun _ h => ha h.1
  generalize p ∩ Tr Z V (⋃ c, candT (.key c)) = p at hb hs
  have h2 := hg.1.2 hk
  have ch (x : Fin 2) (d) : (V.goods.map fun c => V.num (.cand (.key c))).getD x d = V.chosen x := by
    have : x.val < V.goods.length := by omega
    rw [View.chosen, List.getD_eq_getElem _ _ this, List.getD_eq_getElem _ _ (by simpa using this), List.getElem_map]
  rw [goods_eq]
  refine Plays.need (by simpa using h2) ?_
  refine Plays.then (plays_mul (fun i => V.square (.gram i)) fun ω hω i => square_eq (β := .gram i) (hb hω) hk) ?_
  rw [show List.getD _ 0 _ = _ from ch 0 _, show List.getD _ 1 _ = _ from ch 1 _]
  refine (Plays.bind (plays_atMost hb hk 0 (hs 0)) ?_ (Set.empty_disjoint lateN)).mono (Set.empty_union _).le rfl
  refine (Plays.bind (plays_atMost (fun _ h => hb h.1) hk 1 fun ω hω => hs 1 ω hω.1) ?_ (Set.empty_disjoint lateN)).mono
    (Set.empty_union _).le rfl
  have hc : p ∩ Tr Z V {.inr (.o 0)} ∩ Tr Z V {.inr (.o 1)} ⊆ Aux Z V := fun _ h => hb h.1.1
  generalize p ∩ Tr Z V {.inr (.o 0)} ∩ Tr Z V {.inr (.o 1)} = p at hc
  refine Plays.bind' (plays_tied (ι := Fin 2) hc (fun _ : Unit => .bits) (fun _ _ _ => rfl) (fun _ => hk) (fun _ i => i)
    (fun _ x => shows_mask (r := .bits) hk nofun fun _ h => by rcases h with ⟨h, -⟩ | h <;> cases h)
    fun ω _ _ x => congrArg _ (by fin_cases x <;> rfl)) ?_ (by simp [kN, sN, Set.disjoint_range_iff])
  refine Plays.bind (plays_bits qmS (fun x y e => by cases x; cases y; cases e; rfl) (fun _ => hk) hq) ?_
    (by simp [kN, sN, Set.disjoint_range_iff])
  refine (Plays.bind' (plays_tied (fun _ h => hc h.1) .tz (fun _ _ h => RowId.tz.inj h) (fun _ => hk) (fun _ => tzIx)
    (fun b x => shows_mask (r := .tz b) hk nofun fun _ h => by rcases h with ⟨h, -⟩ | h <;> cases h)
    fun ω _ b x => congrArg _ ?_) ?_ (Set.disjoint_empty _)).mono (Set.union_empty _).le rfl
  · rcases x with x | x <;> fin_cases x <;> rfl
  · have := plays_labels (Z := Z) (V := V) (pre := p ∩ Tr Z V (sT qmS)) Lab.Δ
    rw [show V.told ∘ Lab.Δ = Auth.of (.of V.s V.gm) (alpha .tag) V.tags - fun p => V.base (.inl p) from hv ▸ rfl] at this
    refine Plays.done this ?_
    simp only [teeFrom, rowFrom, rowOf, View.held, reduceCtorEq, if_false]; rfl
theorem plays_making (hG : G.Ok) (hp : pre ⊆ Aux Z V) (hq : V.Squares) (hg : V.Goods ∧ V.Cubes) (hk : V.k = .keygen) {ρ : ℕ}
    (hr : V.r = (G.cls ρ).row) : Plays Z V pre (keygen G ρ V.g) {x | Free V.k x} (Open V)
      ⟨dealt G (G.t ρ) V, fun p => V.sh (.Δ p), moveFrom V.sh V.held, teeFrom V.sh V.held⟩ (Trail.making V (G.t ρ)) := by
  refine (plays_making₀ hG hp hq hg hk hr).mono ?_ ?_
  · rw [hk]
    simp only [makeN, dealN, midN, candN, lateN, Set.union_subset_iff, Set.iUnion_subset_iff]
    exact ⟨Set.range_subset_iff.2 fun _ => ⟨.inl rfl, nofun⟩, ⟨Set.range_subset_iff.2 fun _ => ⟨.inl rfl, nofun⟩,
      Set.range_subset_iff.2 fun _ => trivial⟩, Set.range_subset_iff.2 fun _ => ⟨rfl, nofun⟩, free_move (.inl rfl),
      Set.range_subset_iff.2 fun l => free_mask (first_uses (r := .tag) trivial l) rfl, fun _ => free_signs fun _ => rfl,
      free_keys fun _ => rfl, free_signs fun _ => rfl, free_keys fun _ => rfl⟩
  · ext y
    rcases y with (_ | ⟨_ | _ | _, _, _⟩ | _ | _ | _ | _) | _ | (_ | _) | x | _ | _ | _
    all_goals try fin_cases x
    all_goals simp [Open, tritT, makeT, lateT, candT, dealT, sT, numS, qmS, Sign.Uses, NumId.Uses, Cand.Uses, View.Shows, hk, Kind.Deals]
end Block.Joined.Names
