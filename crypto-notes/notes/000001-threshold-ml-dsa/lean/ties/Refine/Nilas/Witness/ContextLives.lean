import Refine.Nilas.Witness.Context
import Refine.Nilas.Witness.Count
import Refine.Nilas.Witness.HostSignsProof
/-!
# The claims on other strings have content

`ContextIsNeeded` and `Code.SignsOthers` speak of the signatures that Sign gives. Here FIPS 204 gives them, on a chosen table of `H`. So does a
signer that gives up on some coins for each message, as one with a bound on passes may.
-/
noncomputable section
namespace Refine.Nilas.Public
open Aeneas Aeneas.Std Common Rust nilas Classical
open Refine.Nilas.Code hiding host game chance
open Refine.Nilas.Seeded (Serves Takes)

/-- On some path the host with no test of the context loses: all calls return, and the verifier passes the forgery. And on some path the public call
gives the first party's signature on the empty message, which Verify takes. -/
def Shown {Y : Setting} (C : Outside Y) (g : Y.Table) (a : Rho × Mat) (x₀ x₁ : Party) : Prop := let O := C.O g a
  (∃ r ∈ (played g a x₀ x₁ (unguarded C.X O)).support, r.2.broke = false ∧ r.2.corrupt = [] ∧ r.2.log = [] ∧
    (∃ v, @verdict (C.X O) r.1 = some (some v)) ∧ @wins Y (C.X O) r.1 r.2) ∧
  ∃ r ∈ (Common.fixed g (host (Y := Y) C.X O (.other 0 (slice []) (slice [])) ⟨[x₀, x₁], [], fun _ => none, 0, [], false, []⟩)).support,
    ∃ σ ∈ r.1, O.verify Y.set x₀.key (Nilas.formatted [] []) σ = true
/-- **Such paths exist**, for two identities of ML-DSA-65 or ML-DSA-87 that the crate makes on calls that are FIPS 204, under a chosen `G` and a
chosen table that answers all messages alike, and for a Sign that gives up on some coins for each message under a Verify that takes all bytes. In
both cases signatures bind no message. -/
def ContextLives : Prop :=
  (∀ row s, s ≠ .MlDsa44 → ∃ (K : Keys) (G : Stream) (Λ : Layout) (S : Stock ⟨2, row, K, s⟩ G Λ), ∃ g a c₀ c₁ x₀ x₁,
    [c₀, c₁].mapM (@enrol (S.X (S.O g a)) s) = some [x₀, x₁] ∧ Shown S.toOutside g a x₀ x₁) ∧
  ∀ Y : Setting, Y.T = 2 → Y.ids ≠ .MlDsa44 → ∃ C : Outside Y, ∀ g a,
    (∀ sk m, ∃ rnd, (C.O g a).sign Y.set sk m rnd = none) ∧ ∃ x₀ x₁, Shown C g a x₀ x₁

open Aeneas.Std.WP Fips204
set_option maxRecDepth 10000
theorem shown_of {Y : Setting} {C : Outside Y} {g a s₀ l₀ i₀ s₁ l₁ i₁} (hT : Y.T = 2) (hi : Y.ids ≠ .MlDsa44) (h₀ : i₀.set = Y.ids)
    (h₁ : i₁.set = Y.ids) (v₀ : Serves Y (C.O g a) i₀) (v₁ : Serves Y (C.O g a) i₁) (ne : bytes i₀.public.val ≠ bytes i₁.public.val)
    (ht : Takes C g a) (zero : ∀ i ∈ [i₀, i₁], ∀ m, ((C.O g a).sign Y.set (bytes i.secret.val) m 0).isSome) :
    Shown C g a ⟨s₀, l₀, some i₀⟩ ⟨s₁, l₁, some i₁⟩ := by
  have any (c : Coins) : c ∈ (unif Coins).support := PMF.mem_support_uniformOfFintype c
  obtain ⟨paths, law, -⟩ := (contextIsNeeded Y C hT hi).2 g a ⟨s₀, l₀, some i₀⟩ ⟨s₁, l₁, some i₁⟩ i₀ i₁ rfl rfl h₀ h₁ v₀ v₁ ne ht
  have sure : True ∈ ((played g a ⟨s₀, l₀, some i₀⟩ ⟨s₁, l₁, some i₁⟩ (unguarded C.X (C.O g a))).map (·.2.coins.length = 2)).support := by
    rw [law]
    exact (PMF.mem_support_bind_iff ..).2 ⟨0, any 0, (PMF.mem_support_map_iff ..).2
      ⟨0, any 0, eq_true ⟨zero _ (.head _) _, zero _ (.tail _ (.head _)) _⟩⟩⟩
  obtain ⟨r, hr, two⟩ := (PMF.mem_support_map_iff ..).1 sure
  obtain ⟨b₁, b₂, b₃, -, won⟩ := paths r hr
  refine ⟨⟨r, hr, b₁, b₂, b₃, won (of_eq_true two)⟩, ?_⟩
  have nil : bytes (slice []).val = [] := slice_bytes (by simp)
  obtain ⟨law, sound⟩ := signsOthers Y C g a ⟨[⟨s₀, l₀, some i₀⟩, ⟨s₁, l₁, some i₁⟩], [], fun _ => none, 0, [], false, []⟩ 0 s₀ l₀ i₀
    (slice []) (slice []) rfl List.not_mem_nil h₀ v₀ (by rw [← bytes_length, nil]; simp) (by rw [nil]; decide) (by rw [nil]; decide) _
    (.tail _ (.head _))
  obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 (law ▸ (PMF.mem_support_map_iff ..).2 ⟨0, any 0, rfl⟩)
  obtain ⟨σ, eσ⟩ := Option.isSome_iff_exists.1 (zero _ (.head _) (Nilas.formatted (bytes (slice []).val) (bytes (slice []).val)))
  have ok := sound r hr σ (e.trans eσ)
  rw [nil] at ok
  exact ⟨r, hr, σ, e.trans eσ, ok⟩

theorem stock_pair (row s) (hi : s ≠ .MlDsa44) {K G Λ} (hG : Expands G (Mldsa.par s)) (S : Stock ⟨2, row, K, s⟩ G Λ) :
    ∃ h : Bytes → Out, ∀ g, (∀ x, g (.h x) = h x) → ∃ a i₀ i₁, Seeded.Paired S.toOutside g a 0 1 i₀ i₁ ∧
      ∀ i ∈ [i₀, i₁], ∀ m, ((S.O g a).sign (setNo s) (bytes i.secret.val) m 0).isSome := by
  obtain ⟨ρ₁, ρ₂, ne, hA⟩ := hG
  obtain ⟨ρ, n1, n2⟩ := third ρ₁ ρ₂
  let Y : Setting := ⟨2, row, K, s⟩
  have hp : Mldsa.par s = ml65 ∨ Mldsa.par s = ml87 := by
    revert hi; cases s
    exacts [fun h => absurd rfl h, fun _ => .inl rfl, fun _ => .inr rfl]
  let T := Quietly.table (Mldsa.par s) ρ₁ ρ₂
  refine ⟨Λ.blocks T, fun g hg => ?_⟩
  let a : Rho × Mat := (ρ, 0)
  have hT : (Λ.long fun x => g (.h x)) = T := (congrArg Λ.long (funext hg)).trans (long_blocks Λ T)
  have st := S.standard g a
  rw [hT] at st
  obtain ⟨serves, takes⟩ := Seeded.controlLives.1 Y G Λ S g a hi
  have key (seed : Coins) (r : Rho) (hr : r = if seed 0 = 0 then ρ₁ else ρ₂) : ∃ i, @enrol (S.X (S.O g a)) s (seed, 0) = some ⟨seed, 0, some i⟩ ∧
      fix 32 (bytes i.public.val) = r ∧ ∀ m, ((S.O g a).sign Y.set (bytes i.secret.val) m 0).isSome := by
    obtain ⟨A, ends, full⟩ := hA r (by rw [hr]; split <;> simp)
    have far : fix 32 (List.ofFn r) ≠ a.1 := by rw [fix_ofFn, hr]; split <;> assumption
    obtain ⟨sk, e⟩ := Quietly.keyGen_ones hp (ρ₁ := ρ₁) (ρ₂ := ρ₂) (G := S.G' a) seed r hr
      ((expandA_apart (S.setAt a).2 _ List.length_ofFn far).trans ends)
    obtain ⟨-, l, paired⟩ := (Fips204.correct _ (stock_par s) (xofOf T (S.G' a)) Mldsa.used _ _).1 _ e
    have made : (S.O g a).keygen (setNo s) seed = some (keyOfOnes _ r A, sk) :=
      (st.keygen s seed).trans (Option.filter_eq_some_iff.2 ⟨e, decide_eq_true full⟩)
    obtain ⟨o, eo, h1, -⟩ := spec_imp_exists (from_seed_spec (S.runs g a).1 s (arr 32#usize seed))
    rw [show Rust.fixed 32 (arr 32#usize seed).val = seed from fixed_arr 32#usize _, made] at h1
    obtain ⟨i, rfl, ei⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨e1, e2⟩ := Prod.mk.inj ei
    refine ⟨i, by unfold enrol; rw [value_ok eo]; rfl, by rw [e1, keyOfOnes, pkEncode_form]; exact fix_append _ _, fun m => ?_⟩
    rw [e2, Setting.set, st.sign, if_pos l]
    exact Quietly.sign_any hp l paired m 0
  obtain ⟨i₀, e₀, r₀, z₀⟩ := key 0 ρ₁ (by simp)
  obtain ⟨i₁, e₁, r₁, z₁⟩ := key 1 ρ₂ (by simp)
  refine ⟨a, i₀, i₁, ⟨e₀, e₁, serves (0, 0) _ e₀, serves (1, 0) _ e₁,
    fun c => ne (r₀.symm.trans ((congrArg (fix 32) c).trans r₁)), takes ?_⟩, fun i h => ?_⟩
  · rw [hT]; exact Quietly.ball_ends (.inl Seeded.forged_len) ml65 (.inl rfl)
  · rcases List.mem_pair.1 h with rfl | rfl <;> assumption
theorem stock_shown (row s) (hi : s ≠ .MlDsa44) {K G Λ} (hG : Expands G (Mldsa.par s)) (S : Stock ⟨2, row, K, s⟩ G Λ) : ∃ g a c₀ c₁ x₀ x₁,
    [c₀, c₁].mapM (@enrol (S.X (S.O g a)) s) = some [x₀, x₁] ∧ Shown S.toOutside g a x₀ x₁ := by
  obtain ⟨h, all⟩ := stock_pair row s hi hG S
  obtain ⟨a, i₀, i₁, ⟨e₀, e₁, v₀, v₁, ne, ht⟩, zero⟩ := all (calm _ h) fun _ => rfl
  exact ⟨_, a, (0, 0), (1, 0), _, _, by rw [List.mapM_cons, List.mapM_cons, e₀, e₁]; rfl, shown_of (C := S.toOutside) rfl hi
    (Seeded.id_set (c := (0, 0)) e₀).1 (Seeded.id_set (c := (1, 0)) e₁).1 v₀ v₁ ne ht zero⟩
theorem even_expands {s} (hi : s ≠ .MlDsa44) : Expands (fun _ => triples (.replicate 256 8192)) (Mldsa.par s) := by
  have hG (p) (hp : p = ml65 ∨ p = ml87) : Expands (fun _ => triples (.replicate 256 8192)) p :=
    ⟨0, 1, fun e => by simpa using congrFun e 0, fun ρ _ =>
      ⟨.replicate _ (.replicate _ (.replicate 256 8192)), (every_eq_some _ _).2 fun r =>
        (every_eq_some _ _).2 fun c => by rw [rej_triples rfl]; simp, Quietly.ones_filled hp ρ⟩⟩
  refine hG _ ?_
  revert hi; cases s
  exacts [fun h => absurd rfl h, fun _ => .inl rfl, fun _ => .inr rfl]

theorem contextLives : ContextLives := by
  refine ⟨fun row s hi => ?_, fun Y hT hi => ?_⟩
  · obtain ⟨⟨Λ, -⟩, all⟩ := stockLive
    obtain ⟨K, -, -, ⟨S⟩⟩ := all Λ 2 row s fun _ => triples (.replicate 256 8192)
    exact ⟨K, _, Λ, S, stock_shown row s hi (even_expands hi) S⟩
  have big := Witness.max_ge
  have sl (s : ℕ) : sigLen s ≤ 4627 := by unfold sigLen; split <;> omega
  let n := if Y.set = 65 then 1952 else 2592
  have ln : 0 < n ∧ n ≤ 2592 := by unfold n; split <;> omega
  have pk (b : Fin 256) : bytes (Witness.vecOf (.replicate n b)).val = .replicate n b :=
    Witness.vecOf_bytes (by rw [List.length_replicate]; omega)
  let sign (s : ℕ) (rnd : Coins) : Option Bytes := if rnd 0 = 0 then some (.replicate (sigLen s) 0) else none
  have len (s rnd σ) (h : σ ∈ sign s rnd) : σ.length = sigLen s := by
    cases (Option.ite_none_right_eq_some.1 h).2; exact List.length_replicate
  have no (s) : sign s 1 = none := rfl
  have yes (s) : (sign s 0).isSome := rfl
  refine ⟨outsideWith Y (fun g a => ⟨fun x => g (.h x), fun _ => a.2, fun _ _ => none, fun s _ _ => sign s, fun _ _ _ _ => true⟩)
    (fun _ _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => ⟨fun _ _ _ h => (nomatch h), fun s _ _ _ σ h => (len s _ σ h).trans_le
      ((sl s).trans (by omega))⟩, fun g a => ⟨fun _ _ => ⟨1, no Y.set⟩, _, _, shown_of (s₀ := 0) (l₀ := 0) (s₁ := 0) (l₁ := 0)
      (i₀ := ⟨Y.ids, Witness.vecOf (.replicate n 0), Witness.vecOf []⟩) (i₁ := ⟨Y.ids, Witness.vecOf (.replicate n 1), Witness.vecOf []⟩)
      hT hi rfl rfl ⟨(congrArg _ (pk 0)).trans List.length_replicate, fun _ _ σ h => ⟨len _ _ σ h, rfl⟩⟩
      ⟨(congrArg _ (pk 1)).trans List.length_replicate, fun _ _ σ h => ⟨len _ _ σ h, rfl⟩⟩ (fun c => ?_) rfl fun _ _ _ => yes Y.set⟩⟩
  exact absurd ((List.replicate_right_inj ln.1.ne').1 ((pk 0).symm.trans (c.trans (pk 1)))) (by decide)
end Refine.Nilas.Public
