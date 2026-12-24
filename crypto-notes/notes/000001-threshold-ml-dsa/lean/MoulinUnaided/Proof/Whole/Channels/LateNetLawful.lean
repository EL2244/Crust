import MoulinUnaided.Proof.Whole.Channels.LateNetBase
import MoulinUnaided.Proof.Whole.Channels.LateNetLaw
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open _root_.Common (Game Nothing)
variable {G : Setup} {It Pad Share Long I Q α β : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {A : Codes G It Pad Share Long} {nb : ℕ}
variable {Λ : Game I R α} {B : Stack G It Pad Share Long Λ.σ R} {Good : Λ.σ → Prop} {view : Λ.σ → View G It}
  {Has : Λ.σ → Party G → Digest G → Prop} {b : Book G It} {s : Λ.σ} {T : Tab Λ.V}

theorem keeps_part {γ δ : Type} (P : PMF γ) (K : γ → PMF γ) (φ : γ → δ) (p : δ → Prop) (h : P = P.bind K)
    (hK : ∀ r, ∀ r' ∈ (K r).support, φ r' = φ r) : P = P.bind fun r => if p (φ r) then K r else .pure r := by
  ext r'
  have zero (r) (hr : φ r' ≠ φ r) : K r r' = 0 := by_contra fun h => hr (hK r r' h)
  by_cases hp : p (φ r')
  · rw [congrArg (· r') h, PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun r => ?_
    split_ifs with h'
    · rfl
    · have : φ r' ≠ φ r := fun e => h' (e ▸ hp)
      rw [zero r this, PMF.pure_apply, if_neg fun e => this (by rw [e])]
  · rw [congrArg (· r') (PMF.bind_pure P).symm, PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun r => ?_
    split_ifs with h'
    · have : φ r' ≠ φ r := fun e => hp (e ▸ h')
      rw [zero r this, PMF.pure_apply, if_neg fun e => this (by rw [e])]
    · rfl
theorem map_fun_const {γ δ : Type} (p : PMF γ) (c : δ) : (p.map fun _ => c) = .pure c := PMF.map_const p c
theorem of_below {x z r} (h : r ∈ (distM 0 ((Pairwise.below Λ).answer x z)).support) : r ∈ (Λ.law x z).support :=
  Bridge.lawM_ofLaw 0 (Λ.law x z) ▸ h
theorem merge_alike {γ : Type} {t : Moulin.Engine.Task G} {π π' : Pairs G γ} (h : Pairwise.Alike t π π') (π₀) : merge t π π₀ = merge t π' π₀ := by
  funext a b; unfold merge; split_ifs with h'
  exacts [h a b h'.1 h'.2.1 h'.2.2, rfl]
theorem merge_self {γ : Type} (t : Moulin.Engine.Task G) (π : Pairs G γ) : merge t π π = π := by funext a b; simp [merge]
variable (hB : B.Lawful Λ Good view Has)
include hB
theorem goes_eq (x off) (z : Unit × (Book G It × Λ.σ) × Tab Λ.V) : (net (I := I) A B).goes (Pairwise.below (game A nb Λ B)) 0 x off z =
    (passing A nb view x off z.2).map fun r => (r.1, (), r.2) := by
  rw [Net.goes]
  show PMF.map _ (run (game A nb Λ B) ((·, ()) <$> Coin.call (Call.pass x off)) z.2) = _
  rw [run_map, run_call, law_pass hB, PMF.map_comp]; rfl
theorem lost_stays (last x) (z : (Book G It × Λ.σ) × Tab Λ.V) : ∀ r ∈ ((atop A nb Λ B last).law x z).support, z.1.1.Le r.2.1.1 := by
  intro r hr
  cases x with
  | pass x off =>
    rw [law_pass hB] at hr
    rcases of_passing hr with ⟨-, rfl⟩ | ⟨y, -, o, -, N, rfl⟩
    exacts [.refl _, (noting ..).le]
  | book => rw [law_book hB] at hr; cases (PMF.mem_support_pure_iff _ _).1 hr; exact .refl _
  | free x => rw [law_free hB last x z r hr]; exact .refl _
theorem fresh_holds (hS : Splits A B) (hz : Fine A nb B Good Has b s) {x off a} (ha : b.aim A B (view s) x = some a) :
    let P := (passing A nb view x off ((b, s), T)).map fun r => (r.1, (), r.2)
    P = P.bind fun o => ((ghost (I := I) A nb B Good view Has).drew ((), (b, s), T) o.1.2).elim (.pure o) fun n =>
      (unif _).map ((sight (I := I) A B).tabled.fitted x a.task n · o) := by
  intro P
  rcases hd : b.deed A B nb (view s) off x with _ | y
  · simp only [P, passing, hd, Option.elim_none, PMF.pure_map, PMF.pure_bind]; rfl
  simp only [P, passing, hd, Option.elim_some, PMF.map_bind, PMF.bind_bind, PMF.map_comp, PMF.bind_map]
  by_cases hx : ∃ c, x = .gate c
  · obtain ⟨c, rfl⟩ := hx
    obtain ⟨z, ρ, h', h1, h2, -, h4, rfl, h5⟩ := of_deed_gate hd
    cases ha.symm.trans h5
    obtain ⟨w, hw, e⟩ := Option.map_eq_some_iff.1 h4
    have := hB.gate h' (A.of (A.sid ρ)) (s, T) hz.good w hw (Classical.arbitrary _)
    rw [e, (of_sees h1).2.2] at this
    conv_lhs => rw [this, PMF.bind_bind]
    refine congrArg _ (funext fun ⟨o, s', T'⟩ => ?_)
    cases o <;> simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, if_false, if_true, PMF.pure_bind, PMF.bind_map,
      Book.note, h1, h2, Function.comp_def, Option.bind_none, Option.bind_some, Option.map_some, Option.getD_none, Option.getD_some,
      map_fun_const, PMF.bind_const, Ghost.drew, Option.elim_none, Option.elim_some]
    exact congrArg₂ PMF.map rfl (by convert rfl)
  let φ (r : Option B.Out × Λ.σ × Tab Λ.V) :=
    (moved B.wave y (view r.2.1).waves).filter fun w => r.1.any B.padded ∧ B.pads s w.2.1 w.2.2 = none
  have := keeps_part _ _ φ (fun w => ∃ w' ∈ w, ∃ n d, b.Key A B (w'.2.1, w'.2.2) n d) (hB.fresh y (s, T) a.task hz.good) fun r r' h => by
    rcases e : φ r with _ | ⟨j, g, L⟩ <;> simp only [φ] at e <;> simp only [e] at h
    · cases (PMF.mem_support_pure_iff _ _).1 h; exact e
    · obtain ⟨π, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
      obtain ⟨e1, e2⟩ := Option.filter_eq_some_iff.1 e
      simp only [φ, (hB.repads r.2.1 g L j _).2.1, e1, Option.any_some,
        (hB.repads r.2.1 g L j _).2.2.2, Option.filter_some, (of_decide_eq_true e2).2, and_self, decide_true, if_true]
  conv_lhs => rw [this, PMF.bind_bind]
  refine Moulin.Base.bind_congr_support fun r hr => ?_
  split_ifs with h
  · obtain ⟨⟨j, g, L⟩, e, n, d, hk⟩ := h
    obtain ⟨e1, e2⟩ := Option.filter_eq_some_iff.1 e
    obtain ⟨e2, e3⟩ := of_decide_eq_true e2
    have nt (o : Option B.Out) (v' : View G It) (h1 : o.any B.padded) (h2 : v'.waves = (view r.2.1).waves) (N) :
        b.note A B (view s) v' o N x = (.wave n d, { b with step := some (j, g, L) }) :=
      ((note_pad hd).1 (j, g, L) (by simp only [trip, h2, e1, h1, filter_true]; rfl)).1.trans (pad_key hk)
    simp only [show φ r = some (j, g, L) from e, φ] at e ⊢
    simp only [e, PMF.bind_map, Function.comp_def, nt r.1 _ e2 rfl, map_fun_const, PMF.bind_const, Ghost.drew, ghost,
      stored_eq hS hz.sound hk, e3, if_true, Option.elim_some, fun π N => nt (some (B.repad g L j π r.2.1).1) (view (B.repad g L j π r.2.1).2)
        (hB.repads r.2.1 g L j π).2.2.2 (by rw [(hB.repads r.2.1 g L j π).2.1]) N]
    exact congrArg₂ PMF.map rfl (by convert rfl)
  · rw [PMF.pure_bind]
    refine congrArg _ (funext fun N => ?_)
    have : (ghost (I := I) A nb B Good view Has).drew ((), (b, s), T) (b.note A B (view s) (view r.2.1) r.1 N x).1 = none := by
      have hn := noting (A := A) (B := B) (b := b) (v := view s) (v' := view r.2.1) r.1 N x
      rcases e : (b.note A B (view s) (view r.2.1) r.1 N x).1 with _ | _ | _ | no | ⟨n, d⟩
      any_goals rfl
      · exfalso
        generalize b.note A B (view s) (view r.2.1) r.1 N x = m at hn e
        cases hn with
        | gated => exact hx ⟨_, rfl⟩
        | next c r ns held y d e d' e' ρ n x => rcases next_cases (A := A) (B := B) (c := c) (j := y.seat) n _ x with e' | ⟨_, _, _, e'⟩ <;>
            rw [e'] at e <;> cases e
        | opened | turned => rcases pad_cases (A := A) (B := B) (b := b) _ with e' | ⟨_, _, _, _, _, e'⟩ <;> rw [e'] at e <;> cases e
        | _ => cases e
      · rcases ht : trip B y (view r.2.1) r.1 with _ | w
        · exact absurd e ((note_pad hd).2 ht n d)
        have hk := key_of_pad (((note_pad (N := N) hd).1 w ht).1 ▸ e)
        refine if_neg fun h0 => h ⟨w, Option.filter_eq_some_iff.2 ⟨(Option.filter_eq_some_iff.1 ht).1, decide_eq_true
          ⟨(Option.filter_eq_some_iff.1 ht).2, (stored_eq hS hz.sound hk).symm.trans h0⟩⟩, n, d, hk⟩
    simp only [Function.comp_apply, this, Option.elim_none]
end MoulinUnaided.Whole.DigestLayer
