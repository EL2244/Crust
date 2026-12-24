import Common.Hops.Proof.LawVia
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellPlainBase
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellText
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell.Pl
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G} {r w : ℕ}
  {S : Kept T} {t : Right T} {α γ : Type}
theorem logger_fst {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (c : Z → Bool) (p : Prog Z V α) (l : Seen V) :
    (fixed g (p.serve (logger c) l)).map Prod.fst = fixed g p := by
  induction p generalizing l with
  | ret a => exact PMF.pure_map ..
  | draw q k ih => exact (PMF.map_bind ..).trans (congrArg _ (funext fun b => ih b l))
  | ask z k ih => exact ih _ _
theorem couple (hk : Keeps) (f : Fit T C' ld w) (hI : Inv g S) {x : Call T} (hx : ¬ x.isOra) (μ : PMF γ) (a : γ → x.Reply × Now T)
    (b : γ → x.Reply × Right T) (ha : fixed g ((serve x S.1).via signer) = μ.map a) (hb : fixed g (right C' ld r x t) = μ.map b)
    (tie : ∀ c ∈ μ.support, ∀ y ∈ (fixed g (left x S)).support, (y.1, y.2.1) = a c → Inv g y.2 → Ext S y.2 → Tie g C' ld r y (b c))
    (F : x.Reply × Kept T → ℝ≥0∞) (F' : x.Reply × Right T → ℝ≥0∞) (hF : ∀ y y', Inv g y.2 → Tie g C' ld r y y' → F y ≤ F' y') :
    avg (fixed g (left x S)) F ≤ avg (fixed g (right C' ld r x t)) F' := by
  let Φ (z : x.Reply × Now T) := ⨅ c ∈ μ.support, ⨅ _ : z = a c, F' (b c)
  have m : (fixed g (left x S)).map (fun y => (y.1, y.2.1)) = μ.map a := by
    rw [← ha, left, if_neg hx, fixed_map, PMF.map_comp]; exact logger_fst g watch _ S.2
  calc _ ≤ avg (fixed g (left x S)) (Φ ∘ fun y => (y.1, y.2.1)) := avg_le_avg fun y hy => le_iInf₂ fun c hc => le_iInf fun e =>
        have k := (hk G T C' ld w g f).2.1 x S hI y hy
        hF _ _ k.1 (tie c hc y hy e k.1 k.2)
    _ = avg μ (Φ ∘ a) := by rw [← avg_map, m, avg_map]
    _ ≤ _ := by rw [hb, avg_map]; exact avg_le_avg fun c hc => (iInf₂_le c hc).trans (iInf_le _ rfl)
theorem serve_pub (p : X T α) (b : Box' T) : (p.via pub).serve (answer C' ld 0) b = (·, b) <$> p.via base := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih =>
    show (answer C' ld 0 (.pub z) b).bind _ = _
    rw [answer, ask_zero]; exact congrArg (Prog.ask (Sum.inl z)) (funext ih)
theorem low_signer (p : Low T α) : (low p).via signer = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
theorem ora : Steps fun x _ _ => x.isOra := by
  intro G T C' ld w g r x S t _ _ hx hI hC F F' hF
  rcases x with z | _ | _ | _ | _ | _ | _ | _ | _ <;> try cases hx
  have a : fixed g (left (.ora z) S) = .pure (g (.inl z), S) := by
    simp only [left, serve, Call.isOra, refused, if_true, true_or, Hop.via_map, low_signer, fixed_map]
    exact (congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..)
  have b : fixed g (right C' ld r (.ora z) t) = .pure (g (.inl z), t) := by
    have := serve_pub (C' := C') (ld := ld) ((·, t.1) <$> call z : X T _) t.2
    rw [Hop.via_map] at this
    exact (congrArg (fun p => fixed g (_ <$> p)) this).trans (by rw [fixed_map, fixed_map]; exact (congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..))
  rw [a, b, avg_pure, avg_pure]; exact hF _ _ hI (.inr (.inr ⟨rfl, hC⟩))
theorem serve_bare (fresh : S.1.2.forged = none) {x : Call T} (hx : ¬ x.isOra) (hb : brought S.1.1 x = pure []) :
    serve x S.1 = work' x S.1 := by
  rw [serve, if_neg (by simp [fresh, hx]), hb]; rfl
theorem name (hk : Keeps) : Steps fun x _ _ => x matches .name _ := by
  intro G T C' ld w g r x S t f _ hx hI hC
  rcases x with _ | p | _ | _ | _ | _ | _ | _ | _ <;> try cases hx
  let c := S.1.1.description = none ∧ p ∉ S.1.1.away ∧ Injective p.keys ∧ ∀ i, Honest i → S.1.1.vk i = some (p.keys i)
  refine couple hk f hI (by simp [Call.isOra]) (.pure ()) (fun _ => ((), if c then { S.1.1 with description := p } else S.1.1, S.1.2))
    (fun _ => ((), if c then { t.1 with params := p } else t.1, t.2)) ?_ ?_ fun _ _ y _ e _ hE => .inr (.inr ⟨rfl, ?_⟩)
  · rw [serve_bare hC.fresh (by simp [Call.isOra]) rfl, PMF.pure_map]; rfl
  · rw [PMF.pure_map]; simp only [c, ← hC.params, ← hC.away, ← hC.vk]; rfl
  obtain ⟨u, s, l⟩ := y
  obtain rfl : s = _ := congrArg Prod.snd e
  by_cases k : c
  · simp only [if_pos k] at hE ⊢
    have n : S.1.2.past = [] := List.eq_nil_iff_forall_not_mem.2 fun q a => by
      obtain ⟨m, a⟩ := List.getElem?_of_mem a; obtain ⟨_, p, b, _⟩ := hI.past m q a; simp [k.1] at b
    have hr : t.1.run = none := (hC.toss (by rw [hC.mine.1]; simp [mineOf, n])).2
    exact { hC with
      params := rfl, pid := by simpa [n] using hC.pid
      roots := fun V a => (hC.roots V a).imp fun _ y => ⟨foreign_mono y.1 hE, y.2⟩
      macs := fun x a => later_mono (hC.macs x a) hE, pads := fun x a => later_mono (hC.pads x a) hE
      signers := ⟨hC.signers.1, fun n x y a b => signs_frame (hC.signers.2 n x y a b) hE rfl rfl (fun R a b => ⟨R, a, b, rfl, rfl⟩)
        (fun _ a => a) fun _ => ⟨rfl, rfl, fun _ => rfl⟩⟩
      run := fun R a => by simp [hr] at a }
  · simp only [if_neg k] at hE ⊢
    exact corr_quiet hC f hE rfl rfl hC.fresh (by rw [← hC.away]) rfl rfl rfl rfl (fun _ => .inl) (fun _ => .inl) fun _ => .inl
end Rime.Estimates.Repair.Still.Keygen.Shell.Pl
