import Refine.MoulinSealedBound.AdaptiveMoves.Whole.Statement
import Refine.MoulinSealedBound.AdaptiveMoves.Whole.Same
/-! # The code reads finitely many points of the tables, so the premise holds at some count -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves.Whole
open Classical Function Common Common.Threshold Shared.Games Moulin.Proof
open Refine.Moulin (Tables Rest Point)
open MoulinMajority.Adaptive (Setup Party)
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open Same
abbrev Dr := Refine.Moulin.Drawn

/-- F reads finitely many points of the tables. -/
def Dep {β : Type} (F : Dr → β) : Prop := ∃ S : Finset Point, ∀ d d' : Dr, (∀ z ∈ S, d z = d' z) → F d = F d'
theorem Dep.at (z : Point) : Dep (fun d => d z) := ⟨{z}, fun _ _ h => h z (Finset.mem_singleton_self _)⟩
theorem Dep.of {β γ : Type} {F : Dr → β} {H : Dr → γ} (h : Dep F) (e : ∀ d d', F d = F d' → H d = H d') : Dep H :=
  let ⟨S, hS⟩ := h; ⟨S, fun d d' u => e d d' (hS d d' u)⟩
theorem Dep.pair {β γ : Type} {F : Dr → β} {H : Dr → γ} (h : Dep F) (k : Dep H) : Dep (fun d => (F d, H d)) :=
  let ⟨S, hS⟩ := h; let ⟨S', hS'⟩ := k
  ⟨S ∪ S', fun d d' u => Prod.ext (hS d d' fun z m => u z (Finset.mem_union_left _ m)) (hS' d d' fun z m => u z (Finset.mem_union_right _ m))⟩
theorem Dep.of2 {β γ δ : Type} {F : Dr → β} {H : Dr → γ} {J : Dr → δ} (h : Dep F) (k : Dep H) (e : ∀ d d', F d = F d' → H d = H d' → J d = J d') : Dep J :=
  (h.pair k).of fun d d' u => e d d' (congrArg Prod.fst u) (congrArg Prod.snd u)
theorem Dep.pi {ι : Type} [Finite ι] {β : ι → Type} {F : Dr → (i : ι) → β i} (h : ∀ i, Dep (fun d => F d i)) : Dep F := by
  choose S hS using h
  have := Fintype.ofFinite ι
  exact ⟨Finset.univ.biUnion S, fun d d' u => funext fun i => hS i d d' fun z m => u z (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, m⟩)⟩

instance (ty : Aeneas.Std.UScalarTy) : Finite (Aeneas.Std.UScalar ty) :=
  Finite.of_injective (fun x => x.bv.toFin) fun x y h => by cases x; cases y; congr 1; exact BitVec.toFin_injective h
instance {α : Type} [Finite α] : Finite (Aeneas.Std.Slice α) :=
  have := (List.finite_length_le α Aeneas.Std.Usize.max).to_subtype
  Finite.of_injective (β := {l : List α | l.length ≤ Aeneas.Std.Usize.max}) (fun s => ⟨s.val, s.property⟩) fun a b h => Aeneas.Std.Slice.ext a b (congrArg Subtype.val h)
instance {α : Type} [Finite α] : Finite (Aeneas.Std.alloc.vec.Vec α) :=
  Finite.of_injective (fun s => s.slice) fun a b h => by cases a; cases b; congr 1
instance : Finite Aeneas.Std.Str := inferInstanceAs (Finite (Aeneas.Std.Slice Aeneas.Std.U8))

variable (K : MoulinMajority.Kem) (r : Rest)
theorem depCall (f : MoulinMajority.Fun) : Dep (fun d => (tablesOf K r d).call f) := by
  cases f with
  | hash y => exact Dep.at (.inr (.hash y))
  | prf k s y => exact Dep.at (.inr (.prf k s y))
  | g s y =>
    by_cases h : s = MoulinMajority.label "tie" ∧ ∃ x : Dig × Omega × Fin 21, y = MoulinMajority.encode [List.ofFn x.1, MoulinMajority.pack [(false, 12)] (MoulinMajority.ofP (Moulin.Engine.nth x.2.1)), MoulinMajority.le 2 x.2.2]
    · refine ((Dep.at (.inr (.g s y))).pair (Dep.at (.inl (.tie h.2.choose.1 h.2.choose.2.1)))).of fun d d' e => ?_
      have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
      dsimp only at e1 e2
      simp only [Tables.call, dif_pos h, tablesOf]
      funext n; rw [e1, e2]
    · refine (Dep.at (.inr (.g s y))).of fun d d' e => ?_
      simp only [Tables.call, dif_neg h, tablesOf]; exact e
theorem depHash (y) : Dep (fun d => (tablesOf K r d).core.hash y) := depCall K r (.hash y)
theorem depG (s y) : Dep (fun d => (tablesOf K r d).core.g s y) := (depCall K r (.g s y)).of fun d d' e => by
  show Tables.whole _ _ = Tables.whole _ _; rw [e]; rfl
theorem depPrf (k s y) : Dep (fun d => (tablesOf K r d).core.prf k s y) := (depCall K r (.prf k s y)).of fun d d' e => by
  show Tables.whole _ _ = Tables.whole _ _; rw [e]; rfl
theorem dep256 (y) : Dep (fun d => (tablesOf K r d).core.shake256 y) := (Dep.at (.inl (.h y))).of fun d d' e => by
  funext i; show Tables.shake256 _ _ _ = Tables.shake256 _ _ _; simp only [Tables.shake256, tablesOf]; rw [show d (.inl (.h y)) = d' (.inl (.h y)) from e]
theorem dep128 (y) : Dep (fun d => (tablesOf K r d).core.shake128 y) := by
  by_cases h : ∃ p, y = Tables.spotBytes p
  · refine (Dep.at (.inl (.a h.choose.1))).of fun d d' e => ?_
    funext i; show Tables.shake128 _ _ _ = Tables.shake128 _ _ _
    simp only [Tables.shake128, Tables.spotStream, tablesOf]
    split_ifs with c
    · rw [show d (.inl (.a c.1.choose.1)) = d' (.inl (.a c.1.choose.1)) from e]
    · rfl
  · refine ⟨∅, fun d d' _ => ?_⟩
    funext i; show Tables.shake128 _ _ _ = Tables.shake128 _ _ _
    simp only [Tables.shake128, tablesOf]
    rw [dif_neg fun c => h c.1, dif_neg fun c => h c.1]
set_option maxRecDepth 20000 in
open moulin_core in
theorem depAgree : ∃ S : Finset Point, ∀ d d' : Dr, (∀ z ∈ S, d z = d' z) → AgreeH (tablesOf K r d).ext (tablesOf K r d').ext := by
  let X (d : Dr) : moulin_core.Ext := (tablesOf K r d).core
  have a1 : Dep fun d => @hash.hash (X d) := .pi fun l => .pi fun p => (depHash K r _).of fun d d' e => by simp only [hash.hash, hash.digestOf]; exact congrArg (fun u => Aeneas.Std.Result.ok (Rust.arr _ u)) e
  have a2 : Dep fun d => @hash.hash_owned (X d) := .pi fun l => .pi fun p => (depHash K r _).of fun d d' e => by simp only [hash.hash_owned, hash.digestOf]; exact congrArg (fun u => Aeneas.Std.Result.ok (Rust.arr _ u)) e
  have a3 : Dep fun d => @hash.hash_encoded (X d) := .pi fun l => .pi fun p => (depHash K r _).of fun d d' e => by simp only [hash.hash_encoded, hash.digestOf]; exact congrArg (fun u => Aeneas.Std.Result.ok (Rust.arr _ u)) e
  have a4 : Dep fun d => @hash.lanes (X d) := .pi fun y => .pi fun n =>
    (Dep.pi (β := fun _ : Fin 4 => Xof) (F := fun d l => (X d).shake256 (laneInput (Rust.bytes y.val) n.val l)) fun l => dep256 K r _).of fun d d' e => by
      have e (j : ℕ) : (X d).shake256 (laneInput (Rust.bytes y.val) n.val (j % 4)) = (X d').shake256 (laneInput (Rust.bytes y.val) n.val (j % 4)) := congrFun e ⟨j % 4, Nat.mod_lt _ (by decide)⟩
      simp only [hash.lanes, wordOfFour, e]
  have a5 : Dep fun d => @hash.g (X d) := .pi fun l => .pi fun p => (depG K r _ _).of fun d d' e => congrArg (fun u => Aeneas.Std.Result.ok (hash.opened _ u)) e
  have a6 : Dep fun d => @hash.g_under (X d) := .pi fun k => .pi fun l => .pi fun p => (depG K r _ _).of fun d d' e => congrArg (fun u => Aeneas.Std.Result.ok (hash.opened _ u)) e
  have a7 : Dep fun d => @hash.prf (X d) := .pi fun k => .pi fun l => .pi fun p => (depPrf K r _ _ _).of fun d d' e => congrArg (fun u => Aeneas.Std.Result.ok (hash.opened _ u)) e
  have a8 : Dep fun d => @hash.prf_owned (X d) := .pi fun k => .pi fun l => .pi fun p => (depPrf K r _ _ _).of fun d d' e => congrArg (fun u => Aeneas.Std.Result.ok (hash.opened _ u)) e
  have a9 : Dep fun d => @hash.seeded (X d) := .pi fun k => .pi fun l => .pi fun p => (depG K r (hash.labelled (Rust.toStr "core/seed")) (encoded [Rust.bytes k.val, Rust.bytes l.val, Rust.le 8 p.val])).of fun d d' e => by
    unfold hash.seeded; rw [show (X d).g _ _ = (X d').g _ _ from e]
  have a10 : Dep fun d => @hash.shake (X d) := .pi fun n => .pi fun p => (dep256 K r (Rust.parts p.val).flatten).of2 (dep128 K r (Rust.parts p.val).flatten) fun d d' e1 e2 => by
    unfold hash.shake; rw [show (X d).shake256 (Rust.parts p.val).flatten = (X d').shake256 (Rust.parts p.val).flatten from e1, show (X d).shake128 (Rust.parts p.val).flatten = (X d').shake128 (Rust.parts p.val).flatten from e2]
  have a11 : Dep fun d => @hash.Four.join (X d) := (dep256 K r []).of fun d d' e => by
    have e1 : (X d).shake256 [] = (X d').shake256 [] := e
    funext s; simp only [hash.Four.join, e1]
  obtain ⟨S, hS⟩ := a1.pair (a2.pair (a3.pair (a4.pair (a5.pair (a6.pair (a7.pair (a8.pair (a9.pair (a10.pair a11)))))))))
  refine ⟨S, fun d d' u => ?_⟩
  have e := hS d d' u
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := e
  exact ⟨⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩, rfl, rfl, rfl⟩

section
variable {X Y : Tables} (h : AgreeH X.ext Y.ext)
include h
theorem feeds0_eq {G V} (N : MoulinMajority.Sealed.OnBytes.Setting G V) (st d p e y) : Refine.MoulinSealedBound.feeds N X st d p e y = Refine.MoulinSealedBound.feeds N Y st d p e y := by
  unfold Refine.MoulinSealedBound.feeds
  rw [hm_sealed_party_Prepare_round h, hm_sealed_party_Prepare_handed h, hm_sealed_party_Prepare_disclose h,
    hm_prepare_Either_Insts_Moulin_majorityPrepareProgram h, hm_sign_Batch_sign h, hm_sign_Signing_round h]
theorem sharing_eq {β} (n c k) (f : _ → Option β) : Moves.sharing X n c k f = Moves.sharing Y n c k f := by
  unfold Moves.sharing
  rw [show @moulin_core.fips.Matrix.expand X.core = @moulin_core.fips.Matrix.expand Y.core from core_fips_Matrix_expand h.core]
theorem step_eq {G : MoulinMajority.Setup} (T pk i seed hedge d x) (c : ∀ j : MoulinMajority.Party G, X.hashOf "cohort" [T.bytes pk (G.committee j)] = Y.hashOf "cohort" [T.bytes pk (G.committee j)]) :
    Moves.step (G := G) T X pk i seed hedge d x = Moves.step T Y pk i seed hedge d x := by
  have o (p a b u j) : Moves.opens (G := G) T X pk i seed hedge d p a b u j = Moves.opens T Y pk i seed hedge d p a b u j := by
    unfold Moves.opens
    simp only [sharing_eq h, c, hm_sealed_party_Reshare_take h, hm_sealed_party_Reshare_give h, hm_sealed_party_KeyGen_start h,
      hm_sealed_party_PrepareEither_start h]
  have f (p) : Moves.feeds (G := G) T X pk i d p = Moves.feeds T Y pk i d p := by
    unfold Moves.feeds
    simp only [feeds0_eq h, hm_sealed_party_KeyGen_round h, hm_sealed_party_KeyGen_confirm h, hm_sealed_party_Reshare_round h,
      hm_sealed_party_Reshare_confirm h, hm_committee_Share_write h, hm_committee_Share_read h]
  have g (p k a y) : Moves.files (G := G) X d p k a y = Moves.files Y d p k a y := by
    unfold Moves.files
    simp only [hm_key_file_report h, hm_key_file_sign h]
  unfold Moves.step
  split <;> simp only [o, f, g]
end

/-- It asks for the points of a list, and goes on with a table that holds the answers. -/
def collect {α : Type} : List Point → Dr → (Dr → α) → Prog Point Point.Ans α
  | [], t, k => .ret (k t)
  | z :: L, t, k => .ask z fun y => collect L (update t z y) k
theorem collect_plain {α : Type} (k : Dr → α) : ∀ (L : List Point) t n, L.length ≤ n → Law.Plain (fun _ => true) (collect L t k) n
  | [], _, _, _ => trivial
  | z :: L, t, n, h => ⟨rfl, by simp at h; omega, fun y => collect_plain k L _ _ (by simp at h; omega)⟩
theorem collect_fixed {α : Type} (k : Dr → α) (d : Dr) : ∀ (L : List Point) (t : Dr), ∃ t' : Dr, fixed d (collect L t k) = .pure (k t') ∧ ∀ z, (z ∈ L ∨ t z = d z) → t' z = d z
  | [], t => ⟨t, rfl, fun z h => h.elim (by simp) id⟩
  | x :: L, t => by
    obtain ⟨t', e, u⟩ := collect_fixed k d L (update t x (d x))
    refine ⟨t', e, fun z h => u z ?_⟩
    by_cases c : z = x
    · subst c; exact .inr (update_self ..)
    · rcases h with h | h
      · exact .inl ((List.mem_cons.1 h).resolve_left c)
      · exact .inr (by rw [update_of_ne c]; exact h)

/-- The program reads all inputs that the code can name. -/
theorem someCount_holds : SomeCount := fun G T K r => by
  obtain ⟨S, hS⟩ := depAgree K r
  let co (s : Store G) (j : Party G) : Point := .inr (.hash (MoulinMajority.encode [MoulinMajority.label "cohort", (old T).bytes (G := G.static ∅) s.2.pk (G.committee j)]))
  let L (s : Store G) : List Point := S.toList ++ (Finset.univ : Finset (Party G)).toList.map (co s)
  let t₀ : Dr := fun z => (Point.dist z).support_nonempty.some
  refine ⟨fun i s l => if l = [] then .ret {} else collect (L s) t₀ fun t => (again T (tablesOf K r t) i s l).getD {}, S.card + Fintype.card (Party G), fun i s l => ?_, ?_⟩
  · dsimp only
    split_ifs with c
    · trivial
    · refine collect_plain _ _ _ _ ?_
      have : 1 ≤ l.length := List.length_pos_iff.2 c
      simp only [L, List.length_append, Finset.length_toList, List.length_map, Finset.card_univ]
      exact Nat.le_mul_of_pos_right _ this
  · intro d i spare hedge seeds l b s _ e
    dsimp only
    split_ifs with c
    · subst c; cases e; rfl
    · obtain ⟨t, ht, u⟩ := collect_fixed (fun t => (again T (tablesOf K r t) i s l).getD {}) d (L s) t₀
      rw [ht]
      have ag := hS t d fun z m => u z (.inl (List.mem_append_left _ (Finset.mem_toList.2 m)))
      have ch (j : Party G) : t (co s j) = d (co s j) := u _ (.inl (List.mem_append_right _ (List.mem_map.2 ⟨j, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩)))
      have hc (w x) : coded T (tablesOf K r t) i s w x = coded T (tablesOf K r d) i s w x := by
        unfold coded
        rw [step_eq (X := tablesOf K r t) (Y := tablesOf K r d) (G := G.static ∅) ag (old T) s.2.pk i s.2.seed s.1.2 w x ch]
      have all : ∀ l, again T (tablesOf K r t) i s l = again T (tablesOf K r d) i s l := fun l => by
        induction l with
        | nil => rfl
        | cons x l ih => simp only [Whole.again, ih, hc]
      rw [all, e]; rfl
theorem someCountOnce_holds : SomeCountOnce := fun G T K r => by
  obtain ⟨S, hS⟩ := depAgree K r
  let co (s : Store G) (j : Party G) : Point := .inr (.hash (MoulinMajority.encode [MoulinMajority.label "cohort", (old T).bytes (G := G.static ∅) s.2.pk (G.committee j)]))
  let L (s : Store G) : List Point := S.toList ++ (Finset.univ : Finset (Party G)).toList.map (co s)
  let t₀ : Dr := fun z => (Point.dist z).support_nonempty.some
  refine ⟨fun i s b x => collect (L s) t₀ fun t => ((coded T (tablesOf K r t) i s b x).map (·.2)).getD {}, S.card + Fintype.card (Party G), fun i s b x => ?_, ?_⟩
  · refine collect_plain _ _ _ _ ?_
    simp only [L, List.length_append, Finset.length_toList, List.length_map, Finset.card_univ]; exact le_rfl
  · intro d i spare hedge seeds l b x y s _ _ _ e
    dsimp only
    obtain ⟨t, ht, u⟩ := collect_fixed (fun t => ((coded T (tablesOf K r t) i s b x).map (·.2)).getD {}) d (L s) t₀
    rw [ht]
    have ag := hS t d fun z m => u z (.inl (List.mem_append_left _ (Finset.mem_toList.2 m)))
    have ch (j : Party G) : t (co s j) = d (co s j) := u _ (.inl (List.mem_append_right _ (List.mem_map.2 ⟨j, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩)))
    have hc : coded T (tablesOf K r t) i s b x = coded T (tablesOf K r d) i s b x := by
      unfold coded
      rw [step_eq (X := tablesOf K r t) (Y := tablesOf K r d) (G := G.static ∅) ag (old T) s.2.pk i s.2.seed s.1.2 b x ch]
    rw [hc, e]; rfl
theorem transfer_of (p : Passes) (t : AdaptiveMoves.Transfer) : Transfer := fun G T K r hS =>
  let ⟨redo, c, h⟩ := someCount_holds G T K r
  ⟨redo, c, h, fun M => ⟨fun A a => ((p G _ T K r redo c M A h a).1 _).trans_le ((t G T K r hS).1 _), fun A a => ((p G _ T K r redo c M A h a).1 _).trans_le ((t G T K r hS).2 _)⟩⟩
end Refine.MoulinSealedBound.AdaptiveMoves.Whole
