import SeedEngine.Witness.ProgramPlain
import SeedEngine.Proof.PlainRules

/-! # Both programs are plain -/
noncomputable section
namespace SeedEngine.Witness.Pair
open Finset Function Classical Setting Proof.Plain

variable {Z : Sizes} {P : (G Z).Program}

theorem laid (hm : P.mask = fun p t => t.2 p) : P.Laid (layout P) := by
  refine ⟨fun a b h h' => Prod.ext (Prod.ext_iff.1 h).1 (funext fun p => ?_), fun a m =>
    ⟨(a.1, fun p => if P.Masked p then m p else a.2 p), Prod.ext rfl (funext fun p => ?_), fun p hp => ?_⟩⟩
  · by_cases hp : P.Masked p
    · simpa [hm] using h' p hp
    · simpa [layout, hp] using congrFun (Prod.ext_iff.1 h).2 p
  · by_cases hp : P.Masked p <;> simp [layout, hp]
  · simp [hm, hp]

theorem pieces_congr {V : Type} [AddCommMonoid V] (g : Src Z.N → V) {t t' : (G Z).Sets → Option (G Z).Stream}
    (h : ∀ U, (t U).map (layout P).src = (t' U).map (layout P).src) : pieces g t = pieces g t' := by
  refine sum_congr rfl fun U _ => ?_
  have e := congrArg (Option.map fun a : Src Z.N × Vector Z => g a.1) (h U)
  exact congrArg (·.getD 0) (((Option.map_map ..).symm.trans e).trans (Option.map_map ..))

variable {view : (G Z).Replies → (G Z).Replies} {A B : Place → Prop}

theorem built_drawn (k) (g : Src Z.N → k.V) : P.Built (layout P) view A B (drawn k g) :=
  Program.Built.family (P := P) (L := layout P) (0 : Fin 1) _ fun a : Src Z.N × Vector Z => ⟨k.up (g a.1), k.up_mem _⟩

theorem built_known (k j) (g : Src Z.N → k.V) : P.Built (layout P) view A B (known k j g) :=
  Program.Built.family (P := P) (L := layout P) (0 : Fin 1) _ fun a : Src Z.N × Vector Z => ⟨k.up (g a.1), k.up_mem _⟩

theorem built_input (hm : P.mask = fun p t => t.2 p) (hs : P.maskSlot = 0) (p : Place) {j value} (hA : A p)
    (hp : P.role p = .input j value) : P.Built (layout P) view A B (held p (some j)) := by
  have := Program.Built.input (P := P) (L := layout P) (view := view) (B := B) (s := P.maskSlot p) hA hp
  rwa [hm, hs] at this

theorem built_kept (hm : P.mask = fun p t => t.2 p) (hs : P.maskSlot = 0) (p : Place) {S φ} (hA : A p)
    (hp : P.role p = .kept S φ) : P.Built (layout P) view A B (held p none) := by
  have := Program.Built.kept (P := P) (L := layout P) (view := view) (B := B) (s := P.maskSlot p) hA hp
  rwa [hm, hs] at this

theorem first_plain : (first Z).Plain (layout (first Z)) := by
  refine ⟨⟨laid rfl, fun p => ?_, ?_, ?_, fun _ => built_known _ _ _, ?_, fun j _ _ h => pieces_congr (·.y j) h,
    fun j _ _ h => pieces_congr (·.R) h⟩, ?_⟩
  · cases p
    case digit i => exact fun x y t t' h => by dsimp only; rw [pieces_congr _ h]
    case bit => exact fun x y t t' h => rfl
    case product => exact fun x y t t' h => by dsimp only; rw [pieces_congr _ h, pieces_congr (·.v) h]
    case void => exact fun x y t t' h => rfl
    case gate =>
      refine ⟨fun t ht => ?_, nofun⟩
      cases List.mem_singleton.1 ht
      exact ⟨built_input rfl rfl (.bit) (by decide : 1 < 2) rfl, built_drawn _ _, rfl⟩
    case shown =>
      refine ⟨nofun, fun w hw => ?_⟩
      rcases List.mem_pair.1 hw with rfl | rfl
      exacts [built_kept rfl rfl .gate (by decide : 2 < 3) rfl, built_drawn _ _]
    case total =>
      refine ⟨fun j x y t t' h => by dsimp only; rw [pieces_congr _ h], fun w hw => ?_⟩
      cases List.mem_singleton.1 hw
      exact built_drawn _ _
    case tag =>
      refine ⟨⟨fun t ht => ?_, nofun⟩, fun _ => respects_of_exact Z.tag_exact⟩
      cases List.mem_singleton.1 ht
      exact ⟨built_known _ _ _, Program.Built.map (P := first Z) (fun _ => Z.resToTag)
        (fun _ => map_respects_of_exact Z.res_exact _) (Program.Built.last (P := first Z) Row4.res ()), rfl⟩
  · rintro c j φ ⟨⟩
    refine ⟨fun t ht => ?_, fun w hw => ?_⟩
    · cases List.mem_singleton.1 ht
      exact ⟨built_known _ _ _, built_known _ _ _, rfl⟩
    · cases List.mem_singleton.1 hw
      exact built_input rfl rfl (.product) (by decide : 1 < 6) rfl
  · exact fun j _ l _ i => built_input rfl rfl (.digit i) (by decide : 1 < 2) rfl
  · rintro (_ | _ | _ | _) (_ | _) u ⟨⟩
    exacts [⟨built_kept rfl rfl .gate trivial rfl, Z.bit_exact⟩, ⟨built_input rfl rfl (.bit) trivial rfl, Z.bit_exact⟩,
      ⟨Program.Built.loose (P := first Z) (p := Place.tag) trivial rfl, Z.tag_exact⟩, ⟨built_known _ _ _, Z.tag_exact⟩]
  · rintro p ⟨S, φ, h⟩
    cases p <;> cases h

theorem second_plain (rid : Digest) : (second Z rid).Plain (layout (second Z rid)) := by
  refine ⟨⟨laid rfl, fun p => ?_, ?_, fun j hj => absurd hj (notMem_empty j),
    fun _ => Program.Built.public' (P := second Z rid) (k := Z.res) (0 : Fin 1) 0, ?_, fun j _ _ _ => rfl,
    fun j _ _ _ => rfl⟩, ?_⟩
  · cases p
    case bit => exact fun x y t t' h => rfl
    case gate =>
      refine ⟨fun t ht => ?_, nofun⟩
      cases List.mem_singleton.1 ht
      exact ⟨.carry _ _ _, .carry _ _ _, rfl⟩
    all_goals trivial
  · rintro c j φ ⟨⟩
    refine ⟨nofun, fun w hw => ?_⟩
    rcases List.mem_pair.1 hw with rfl | rfl
    exacts [built_input rfl rfl (.bit) (by decide : 1 < 2) rfl, .carry _ _ _]
  · rintro (_ | _ | _ | _) (_ | _) u ⟨⟩
    exact ⟨built_kept rfl rfl .gate trivial rfl, Z.bit_exact⟩
  · rintro p ⟨S, φ, h⟩
    cases p <;> cases h

end SeedEngine.Witness.Pair
