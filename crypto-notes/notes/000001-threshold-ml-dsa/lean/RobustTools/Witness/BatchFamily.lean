import RobustTools.Statement.BatchFamily
import RobustTools.Witness.BatchMet
/-! # Settings side by side, one for each number of slots -/
noncomputable section
namespace RobustTools.Witness.Batch
open Finset Function Classical Common
open SeedEngine SeedEngine.Setting SeedEngine.Witness
open SeedEngine.Proof.Plain
namespace Listed
variable (Z : Wide) (S : Finset (Fin Z.N))
/-- The packed program of the library, for the preparers `S`. -/
def role : (p : Z.Place) → Z.setting.Role (Z.kind p.1.1)
  | (x, false) => .kept S ⟨[(Z.drawn x 0, Z.drawn x 1)], []⟩
  | (x, true) => .opened S ⟨[], [Z.kept x, Z.drawn x 2]⟩ .bare
def core : Z.setting.Program := { Z.core with preparers := S, targets := S, role := role Z S, wide := S, narrow := S }
def program : Z.setting.Program := bundled (core Z S) (fun p => some (p.1.1, p.2)) Z.pack
def profile : Z.setting.Profile := { Z.profile with parse := fun x => some ⟨program Z S, x, fun _ c => c.elim⟩ }
theorem unlinked : ¬ (core Z S).Linked := not_nonempty_empty
variable {Z S}
theorem shape (two : 2 * Z.f + 1 ≤ #S) : (core Z S).Shape (profile Z S) := by
  have one : Z.f + 1 ≤ #S := by omega
  have checks (s : Row3) : (core Z S).Checks s := by cases s; exacts [⟨.two, rfl⟩, ⟨.more (), rfl⟩, ⟨.odd (), rfl⟩]
  refine ⟨⟨Subset.rfl, two⟩, fun ⟨x, r⟩ => ?_, one_le_two, fun c => c.elim, fun s o u k => ?_, fun h => absurd h (unlinked Z S),
    fun j hj => absurd hj (notMem_empty _), fun ι => ι.2.elim, ⟨Subset.rfl, two⟩, ⟨Subset.rfl, one⟩, fun _ _ _ => mem_univ _,
    ⟨nodup_toList _, fun l => mem_toList.2 (mem_univ l)⟩,
    fun c => ⟨le_rfl, fun b hb => by rw [List.eq_of_mem_replicate hb]; norm_num, fun _ => mem_univ _⟩, fun c o W v s => ?_, nofun,
    fun _ a b => absurd b a.not_ge, nofun, Program.fair_first rfl rfl, fun _ _ j hj => absurd hj (notMem_empty _),
    fun j hj => absurd hj (notMem_empty _), fun h => absurd h (unlinked Z S), Program.joins_alone rfl⟩
  · cases r
    · refine ⟨⟨le_rfl, ⟨Subset.rfl, one, fun _ => two⟩, ⟨fun t ht => ?_, nofun⟩, checks _⟩, one_le_two⟩
      cases List.mem_singleton.1 ht
      exact ⟨Z.placed _, Z.placed _, rfl⟩
    · exact ⟨⟨one_le_two, ⟨Subset.rfl, one, fun _ => two⟩, ⟨nofun, fun _ _ => Z.placed _⟩, checks _⟩, le_rfl⟩
  · cases k
    exact ⟨Z.placed _, nofun⟩
  · have le := entries_le (core Z S) c o W v s 1 (row_prods_le _ _ o W v 1 (fun ⟨x, r⟩ S φ _ h => by
      cases r <;> rcases h with h | ⟨_, h⟩ <;> cases h <;> simp) (fun a => a.elim) fun _ _ => le_rfl)
    have a : Fintype.card Z.setting.Line ≤
      Fintype.card Z.Place + (Fintype.card Empty + (2 + Fintype.card (Fin Z.N) * (parts 0 + 1))) := card_line Z.setting
    have b := Z.card_place
    have c' := Z.room
    rw [Fintype.card_fin, Fintype.card_empty, show parts 0 + 1 = 1 from rfl] at a
    rw [show (core Z S).lines = univ.toList from rfl, length_toList, card_univ] at le
    rw [if_pos (show (core Z S).Folds c from nofun), Program.products_alone rfl]
    refine fun i hi => ⟨i, ⟨?_, rfl⟩, fun m hm => Option.some.inj hm.2⟩
    show i < 32768
    omega
theorem plain : (core Z S).Plain Z.layout := by
  have built {v A B} (x i) : (core Z S).Built Z.layout v A B (Z.drawn x i) :=
    .family (G := Z.setting) (L := Z.layout) (k := Z.kind x.1) _ _ fun a : Z.Src => ⟨(Z.kind x.1).up (a x i), (Z.kind x.1).up_mem _⟩
  have held {v A B} (x) (h : A (x, false)) : (core Z S).Built Z.layout v A B (Z.kept x) :=
    .kept (G := Z.setting) (P := core Z S) (p := (x, false)) h rfl
  refine ⟨⟨⟨fun a b h h' => Prod.ext h (funext fun x => h' (x, false) trivial), fun a m => ⟨(a.1, fun x => m (x, false)), rfl, ?_⟩⟩,
    fun ⟨x, r⟩ => ?_, fun c => c.elim, fun j hj => absurd hj (notMem_empty j), fun ι => ι.2.elim,
    fun s o u h => ?_, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, fun ⟨x, r⟩ ⟨S, φ, h⟩ => by cases r <;> cases h⟩
  · rintro ⟨x, _ | _⟩ h
    exacts [rfl, h.elim]
  · cases r
    · refine ⟨fun t ht => ?_, nofun⟩
      cases List.mem_singleton.1 ht
      exact ⟨built _ _, built _ _, rfl⟩
    · refine ⟨nofun, fun w hw => ?_⟩
      rcases List.mem_pair.1 hw with rfl | rfl
      exacts [held _ one_lt_two, built _ _]
  · cases h
    exact ⟨held _ trivial, Z.exact _⟩
theorem separates : (core Z S).Separates := by
  have lies {c l} (h : (core Z S).Lies c l) : ∃ p, l = .place p := by
    cases l with
    | place p => exact ⟨p, rfl⟩
    | claim n => exact n.elim
    | coin b => exact absurd h.2 (unlinked Z S)
    | layer j i => exact (i.cast (rfl : parts 0 = 0)).elim0
    | leaves j => exact absurd h.2 (notMem_empty j)
  refine pairsSeparate _ _ (fun c l l' h h' e => ?_) fun _ _ _ => isUnit_one
  obtain ⟨p, rfl⟩ := lies h
  obtain ⟨p', rfl⟩ := lies h'
  exact congrArg _ (Option.some.inj (congrArg Prod.fst e))
theorem when_bundle (p : Z.Place) : (program Z S).round p = (program Z S).when (.bundle (p.1.1, p.2)) :=
  round_bundle rfl fun _ e => congrArg (fun b : Bool => if b then 2 else 1) (Prod.mk.inj (Option.some.inj e)).2
theorem good (spare : (program Z S).Spare) : (program Z S).Good ((core Z S).natural Z.layout 0) (profile Z S) := by
  have many : 2 * Z.f + 1 ≤ #S := by
    have a : 2 * Z.f + Fintype.card (Fin Z.κ) ≤ #S := spare.1
    have := NeZero.pos Z.κ
    simp only [Fintype.card_fin] at a
    omega
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := plainRules _ _ _ _ 0 (shape many) plain
  refine good_bundled ⟨shape many, separates, fun _ _ _ c => c.elim, h₁, h₂, h₃, h₄, h₅, fun h => absurd h (unlinked Z S)⟩ ?_
  rintro ⟨x, r⟩ _ ⟨⟩
  refine ⟨spare, ?_⟩
  cases r
  · refine ⟨when_bundle (x, false), fun t ht => ?_, nofun⟩
    cases List.mem_singleton.1 ht
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨when_bundle (x, true), nofun, fun w hw => ?_⟩
    rcases List.mem_pair.1 hw with rfl | rfl <;> rfl
theorem met (spare : (program Z S).Spare) : ∃ E X M, Met Z.setting E X M ∧
    ∀ x, ∃ y ∈ X.parse x, y.prog.preparers = S ∧ ∀ p, (y.prog.bundle p).isSome := by
  have room := Z.room
  have hX : (profile Z S).Ok fun _ => (core Z S).natural Z.layout 0 := by
    refine ⟨fun x y e => ?_, show 2 ≤ 256 by norm_num, ⟨.two, mem_univ _⟩, Subset.rfl⟩
    cases e
    refine ⟨good spare, ((Exact.fields_le (G := Z.setting) _ fun _ c => Empty.elim c).trans ?_)⟩
    exact (card_le_univ _).trans ((Fintype.card_fin _).trans_le (show Z.N ≤ 256 by omega))
  have large (c : Z.setting.Rg) : Common.q ^ 11 ≤ residues (Z.setting.ring c).Λ := by
    cases c with
    | two => exact le_of_le_of_eq (by norm_num [Common.q]) (residues_galoisField 2 256).symm
    | odd => exact odd.ge
    | more r => exact le_of_le_of_eq (by norm_num [Common.q]) Witness.large.residues_eq.symm
  refine ⟨extra _ id () large, _, _, ⟨inferInstanceAs (Subsingleton Unit), inferInstanceAs (Subsingleton Unit), Z.setting_ok,
    ok_read hX fun _ _ e => Wide.decode _ e.unpair.1, fun x y e => ?_, ⟨0, _, rfl⟩, Nat.one_le_pow _ _ (by norm_num [Common.q]), large,
    fun P r m h => ?_⟩, fun x => ⟨_, rfl, rfl, fun _ => rfl⟩⟩
  · cases e
    exact ⟨fun k => k (⟨.res, 0, 0⟩, true), rfl, fun ⟨_, b⟩ ⟨_, _, _, k⟩ => (by cases b <;> cases k), fun _ l => l.elim⟩
  · exact ⟨Nat.pair (Finite.equivFin _ m) (Finite.equivFin _ h), by simp [Wide.decode_encode], by simp [extra, Wide.decode_encode]⟩
end Listed

/-- 25 holders with `f = 8`, on `k + 1` slots, with a key for each set of `k + 2` holders. -/
def slots (C : Finset (Fin 25)) (plus : Sets (Fin 25) 8) (h : C ⊆ plus.1) (k : Fin 9) : Wide where
  N := 25
  f := 8
  κ := k + 1
  one := by norm_num
  room := by omega
  corrupt := C
  plus := plus
  within := h
  family := {B | #B = k + 2}

/-- **Nine settings among the same 25 holders meet the premises.** A list of `17 + k` preparers packs all places on `k + 1 = M - 2f` slots. -/
theorem nineMet (C : Finset (Fin 25)) (plus : Sets (Fin 25) 8) (h : C ⊆ plus.1) (S : Fin 9 → Finset (Fin 25)) (hS : ∀ k, #(S k) = 17 + k) :
    ∀ k, ∃ E X M, Met (slots C plus h k).setting E X M ∧ ∀ x, ∃ y ∈ X.parse x, y.prog.preparers = S k ∧ ∀ p, (y.prog.bundle p).isSome := by
  intro k
  refine Listed.met (Z := slots C plus h k) (S := S k) ?_
  have κ : Fintype.card (slots C plus h k).setting.σ = k + 1 := Fintype.card_fin _
  have fam (B) : B ∈ (slots C plus h k).setting.family ↔ #B = k + 2 := (@mem_filter _ _ (_) _ _).trans (and_iff_right (mem_univ B))
  have s : #(Listed.program (slots C plus h k) (S k)).preparers = 17 + k := hS k
  have := k.2
  unfold Program.Spare
  simp only [κ, s, fam]
  rw [show (slots C plus h k).f = 8 from rfl]
  refine ⟨by omega, by omega, fun B hB => by omega, fun A _ hA => ?_⟩
  obtain ⟨O, hO, e⟩ := exists_subset_card_eq (s := A) (n := k + 1) (by omega)
  exact ⟨O, hO, e, fun j _ hj => by rw [card_insert_of_notMem hj, e]⟩

end RobustTools.Witness.Batch
