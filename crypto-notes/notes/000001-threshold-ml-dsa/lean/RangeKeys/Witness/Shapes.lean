import RangeKeys.Witness.ShapesStatement
import RangeKeys.Proof.ShapesBase
import RangeKeys.Proof.Sampler
import RangeKeys.Witness.Lists
import RangeKeys.Witness.ListsRun
/-! # Proofs of the witnesses and the control for shapes -/
noncomputable section
namespace RangeKeys.Shapes.Witnessed
open Common ShortLived RangeKeys RangeKeys.Lists RangeKeys.Shapes Classical Finset Function

/-- A deal passes its test in every session whose shape has a key lot, a nonce lot and room for the kept lots. -/
theorem deal_ok {G : Setting} (Y : Pool G) (sh : Fin G.U → Shape G) (κ : Fin G.U) (hN : 1 ≤ G.N) (h1 : 0 < (sh κ).ks)
    (h2 : (sh κ).ks < (sh κ).Λ) (h3 : (sh κ).ks + (sh κ).ny ≤ (sh κ).Λ) : ∃ d : Deal (small Y sh κ), d.Ok := by
  refine ⟨⟨univ, fun _ _ => 0, fun _ => ⟨0, by show 0 < (sh κ).Λ; omega⟩,
    fun _ n => if h : n < (sh κ).ny then ⟨(sh κ).ks + n, by show _ < (sh κ).Λ; omega⟩ else ⟨(sh κ).ks, h2⟩⟩, ?_, fun i => ⟨h1, fun n => ?_, ?_⟩⟩
  · show (G.N - 1) / 3 + 1 ≤ #(univ : Finset (Fin G.N)); rw [card_univ, Fintype.card_fin]; omega
  · dsimp only; split <;> simp
  · intro n hn n' hn' e
    have hn : n < (sh κ).ny := hn
    have hn' : n' < (sh κ).ny := hn'
    simp only [hn, hn', dif_pos] at e
    have := congrArg Fin.val e
    simpa using this
theorem met : Met := by
  intro C hC row G
  have hrow : row ∈ rows := by simp [rows, row]
  obtain ⟨h1, ⟨code, hcode⟩, h3⟩ := Lists.Control.met 128 2 553 C [] row hrow (by norm_num) le_rfl (by simpa using hC) 1024
  obtain ⟨l, hl⟩ := h3 ⟨1024, 0, fun _ => (fun _ => none, [], []), fun _ _ => []⟩ (by norm_num)
  obtain ⟨E, hE⟩ := h1 code hcode (2 ^ 40) (fun _ => l)
  obtain ⟨Z, hZ⟩ := Shapes.fits.2.2 row 8
  have onRow : G.OnRow row := ⟨hrow, rfl, rfl, rfl, rfl, rfl, le_rfl⟩
  let big : Shape G := ⟨553, 250, 16, 186, le_rfl, le_rfl, (by decide : 186 ≤ 186), by decide, (by decide : 16 + (250 - 16) + (186 - 186) ≤ 250), by decide⟩
  let low : Shape G := ⟨100, 48, 4, 34, (by decide : 100 ≤ 553), (by decide : 4 ≤ 16), (by decide : 34 ≤ 186), by decide, (by decide : 16 + (48 - 4) + (186 - 34) ≤ 250), by decide⟩
  refine ⟨_, fun κ => if κ.val = 0 then big else low, Z, E, hE, ?_, onRow, rfl, rfl, ?_, rfl, rfl, rfl, fun κ => ⟨hl, ?_⟩⟩
  · rw [hZ]; exact Sampler.fits G row onRow 8
  · simp only [Pool.calls, Pool.added, Setting.extra, sent, G, Witness.committee]; norm_num
  · refine deal_ok _ _ κ (by decide : 1 ≤ 128) ?_ ?_ ?_ <;> (split <;> simp [big, low])


open RangeKeys.Witness RangeKeys.Lists.Run in
def stranger {G : Setting} {Y : Pool G} {sh : Fin G.U → Shape G} {Z : Kinds} (L : Listing Y) (who : Fin G.D ↪ Party G) (σ : G.Γ.Sig) : Shapes.Adversary Y sh Z := fun i => do
  let pk : PK := ⟨i.1.1, i.1.2, 0⟩
  let mu ← digest (fun x => (call (Shapes.Move.hash x) : Prog (Shapes.Move Y sh Z) Shapes.Move.Reply Out)) pk []
  let o : Out ← call (Shapes.Move.hash (mu ++ w1Encode 0))
  pure ⟨L, pk, who, fun _ => σ, [], [⟨take 48 o, 0, 0⟩]⟩
open RangeKeys.Witness RangeKeys.Lists.Run in
theorem unbound : Unbound := by
  intro G Y sh Z L hN hL ⟨σ⟩ open'
  let who : Fin G.D ↪ Party G := Fin.castLEEmb (by unfold Setting.D Setting.f; omega)
  refine ⟨stranger L who σ, ⟨fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun _ _ _ _ => le_rfl⟩,
    fun _ => ⟨(by decide : 1 ≤ 3), fun _ => ⟨(by decide : 1 ≤ 2), fun _ => ⟨(le_rfl : 1 ≤ 1), fun _ => trivial⟩⟩⟩, Control.sure_of_at _ fun g => At.any _ fun a => At.any _ fun k => ?_⟩
  let H (x : Bytes) : Out := g (.h x)
  let pk : PK := ⟨a.1, a.2, 0⟩
  let ct := take 48 (H (take 64 (H (take 64 (H pk.encode) ++ [])) ++ w1Encode 0))
  refine At.bind (P := (· = (⟨L, pk, who, fun _ => σ, [], [⟨ct, 0, 0⟩]⟩, .empty))) (At.of_eq rfl rfl) ?_
  rintro _ rfl
  refine At.bind (P := id) (fun x hx => ?_) fun ok h => At.pure ⟨h, ?_⟩
  · rw [Run.fixed_onH] at hx
    refine passes_one (σ := ⟨ct, 0, 0⟩) hL rfl rfl (fun _ _ _ => by rw [open']; rfl) ?_ x hx
    refine (Nilas.fixed_accepts ..).trans (congrArg PMF.pure (eq_true ⟨⟨?_, ?_⟩, by simp [weight]⟩))
    · rw [size_lt_iff (by norm_num)]; intro i; simp [centred]
    · exact congrArg (fun w => take 48 (H (_ ++ w1Encode w))) ((w1At_zero a ct (H ct)).symm.trans (w1At_eq ..))
  · simp [Shapes.State.held, Shapes.State.empty]
end RangeKeys.Shapes.Witnessed
