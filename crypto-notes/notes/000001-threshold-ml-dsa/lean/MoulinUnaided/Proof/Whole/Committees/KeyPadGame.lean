import MoulinUnaided.Proof.Whole.Committees.KeyEarlyInv
import MoulinUnaided.Proof.Whole.Committees.KeyPadGameMoves
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset
open scoped ENNReal
variable {G : Setup} {T : Kinds} {N : Hosts G} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B] {α : Type} {H : Bytes → Out} {g : Ghost B.sight} {K : Kem} {f : Prf G T}
  {sk pk : Host N → Bytes} {tab : Slot N → Bytes} {sh : Shifts G T} {w : Ground B N} {u : Notes N T} {nb : ℕ}

theorem duo_layer (hL : Lawful' H g) (x : Up B N) (hI : Inv g true u w.1 w.2.1 w.2.2) (hF : Matched g sh w) :
    Duo sh K sk f tab H g (layer K nb true pk tab x u) w := by
  have no {y : Svc N T} (h : ∀ n e, y ≠ .eval n (.echo e)) : ∀ n e, y = .eval n (.echo e) → Later e := fun n e h' => (h n e h').elim
  cases x with
  | go x e =>
    refine Both.bind (stays hL false) (two_call (sh := sh) (y := .aim x) trivial ((on_aim x w).mono fun a w1 h =>
      (hL.aim x w.1 hI.good _ h.2.2).imp id fun s => And.intro h s)) fun a t w1 _ ⟨ht, ⟨h1, h2, _⟩, hs, ha, hA⟩ => ?_
    subst ht
    have e1 : (w.1.1, w1.1.2) = w1.1 := Prod.ext h2.symm rfl
    simp only [e1] at hs ha hA
    have hI1 : Inv g true u w1.1 w1.2.1 w1.2.2 := h1 ▸ hI.still hs
    have hF1 : Matched g sh w1 := hF.rise hI (rising_net hs.toGrows.rise h1)
    cases a with
    | some a =>
      dsimp only
      split_ifs
      · exact Both.pure ⟨sh, rfl, hF1⟩
      · exact duo_moves hL hI1 hF1 ha (hA a rfl)
    | none =>
      exact Two.duo hI1 hF1 (Two.bind hL (two_go hL x 0 _ hI1.good ha) fun _ _ _ h2 =>
        .pure (rising_net h2.2.toGrows.rise h2.1))
  | ora x =>
    simp only [layer]
    split_ifs with hx
    · refine Two.duo hI hF (Two.bind hL (two_call (y := .ora x) trivial ((on_ora x w).mono fun _ w1 h =>
        (hL.ora x w.1 hI.good hx _ h.2.2).imp id fun s => rising_net (P := Later) ?_ h.1)) fun _ _ _ h => .pure h)
      rw [show w1.1 = (w.1.1, w1.1.2) from Prod.ext h.2.1 rfl]
      exact s.toGrows.rise
    · exact Both.pure ⟨sh, rfl, hF⟩
  | key v j i =>
    exact Two.duo hI hF (Two.bind hL (two_svc' (P := Later) trivial (no fun _ _ e => nomatch e)) fun _ _ _ h => .pure h.rising)
  | seat h =>
    exact Two.duo hI hF (Two.bind hL (two_svc' (P := Later) trivial (no fun _ _ e => nomatch e)) fun _ _ _ h => .pure h.rising)
  | aside j i own label ct =>
    simp only [layer]
    split_ifs
    · exact Two.duo hI hF (Two.bind hL (two_svc' (P := Later) trivial (no fun _ _ e => nomatch e)) fun _ _ _ h =>
        Two.bind hL (two_svc' (P := Later) trivial (no fun _ _ e => nomatch e)) fun _ _ _ h' => .pure (Same.trans _ _ _ h h').rising)
    · exact Both.pure ⟨sh, rfl, hF⟩
  | outside a ct y =>
    simp only [layer]
    split_ifs
    · exact Two.duo hI hF (Two.bind hL (two_svc' (P := Later) trivial (no fun _ _ e => nomatch e)) fun _ _ _ h => .pure h.rising)
    · exact Both.pure ⟨sh, rfl, hF⟩
theorem runs_lost (hL : Lawful' H g) {text s : Bool} (A : Prog (Up B N) (Up.Reply B N) α) : ∀ (u : Notes N T) (w : Ground B N),
    g.lost w.1.2 → ∀ r ∈ (runs H K nb f sk pk tab text s A u w).support, g.lost r.2.2.1.2 := by
  induction A with
  | ret a => intro u w hw r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hw
  | draw p k ih => intro u w hw r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b u w hw r hb
  | ask x k ih =>
    intro u w hw r hr
    obtain ⟨_, ho, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact ih _ _ _ (lost_stays hL _ hw o ho') r hr
theorem runs_ask {text s : Bool} (x : Up B N) (k : x.Reply → Prog (Up B N) (Up.Reply B N) α) (u : Notes N T) (w : Ground B N) :
    runs H K nb f sk pk tab text s (.ask x k) u w = (ground H K f sk tab s (layer K nb text pk tab x u) w).bind fun o =>
      runs H K nb f sk pk tab text s (k o.1.1) o.1.2 o.2 := PMF.bind_map ..
theorem duo_game (hK : Keeps) (hL : Lawful' H g) (A : Prog (Up B N) (Up.Reply B N) α) : ∀ (u : Notes N T) (w : Ground B N) sh,
    Safe g true u w → Matched g sh w → Couple (fun r => g.lost r.2.2.1.2) (fun r r' => r.1 = r'.1 ∧ r.2.2.1 = r'.2.2.1)
      (runs H K nb f sk pk tab true true A u (shifted sh w)) (runs H K nb f sk pk tab true false A u w) := by
  induction A with
  | ret a => exact fun u w sh _ _ => Couple.pure ⟨rfl, rfl⟩
  | draw p k ih =>
    exact fun u w sh hs hF => Couple.bind (L := fun _ => False) Couple.refl (fun b _ _ _ e _ => e ▸ ih b u w sh hs hF)
      fun _ _ h => h.elim
  | ask x k ih =>
    intro u w sh hs hF
    obtain hl | hI := hs
    · exact Couple.lost (runs_lost hL _ u w hl)
    rw [runs_ask, runs_ask]
    refine Couple.bind (duo_layer hL x hI hF) (fun o _ o' ho' ⟨e, sh', ht, hF'⟩ _ => ?_) fun o _ hl => runs_lost hL _ _ _ hl
    rw [e, ht]
    exact ih _ _ _ sh' (hK G T N B g H K nb f sk pk tab hL true false x u w (.inr hI) o' ho') hF'
theorem inv_start (hL : Lawful' H g) {i z} (hz : (i, z) ∈ (distM H B.init).support) (text) :
    Inv (N := N) g text .init (B.notes i, z) .empty fun _ => none := by
  obtain ⟨h1, h2, h3, h4⟩ := hL.init _ hz
  have is {c j t r} : ¬ g.Is (B.notes i, z) c j t r := fun h => by have := h.1.symm.trans (h2 c).1; cases this
  refine ⟨h1, rfl, funext fun c => (h2 c).2.1.symm, fun c j t e => ?_,
    fun r j => ⟨fun h => by simp [Notes.init] at h, fun ⟨_, _, h⟩ => (is h).elim⟩, fun _ _ _ _ _ _ _ h => (is h).elim,
    fun _ _ _ _ h => (is h).elim, fun _ _ _ _ h => (is h).elim, fun _ _ _ h => by simp [Notes.init] at h,
    fun _ _ _ _ h => (is h).elim, fun c _ => (h2 c).2.2, fun c _ => (h2 c).2.1, fun _ _ h => (nomatch h),
    fun r h => (h3 r h).elim, fun _ _ _ _ h => (nomatch h),
    fun _ _ h => by simp at h, fun _ _ _ h => (nomatch h), fun _ n d π h => ?_, rfl, fun _ _ _ h => (nomatch h)⟩
  · have := e.symm.trans (h2 c).1; cases this
  · have := (Option.mem_def.1 h).symm.trans (h4 n d); cases this
theorem hopSeals (hK : Keeps) : HopSeals := by
  intro G T N I₀ Q₀ R₀ B _ g H K nb f sk pk tab hL α pay A i z hp hz w
  have e : shifted 0 w = w := congrArg (fun F => (w.1, w.2.1, F)) (funext fun y => by
    obtain h | ⟨k, r, i, j, rfl⟩ := seals_cases y
    · exact shift_other h
    · rfl)
  have h := duo_game (K := K) (nb := nb) (f := f) (sk := sk) (pk := pk) (tab := tab) hK hL A .init w 0
    (.inr (inv_start hL hz _)) fun _ _ h => nomatch h
  rw [e] at h
  exact Couple.mean_le h (fun r => (hp _ _).1) (fun r _ hl => ((hp _ _).2 hl).ge) fun r r' hr => by
    rw [hr.1, hr.2]
end MoulinUnaided.Whole.Pairwise.OnHosts
