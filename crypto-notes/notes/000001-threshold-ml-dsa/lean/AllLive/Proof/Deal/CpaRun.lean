import AllLive.Proof.Deal.Quiet
import AllLive.Proof.Sessions.StartEarly
/-! # The hybrid over honest parcels: the coins and the key of one party at the start -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
open Rime (Key)
variable {G : Setting} {Q Z α β γ σ τ : Type} {R : Q → Type} {V : Z → Type}

theorem serve_embed (ι : σ → τ) {h : (x : Q) → σ → Prog Z V (R x × σ)} {H : (x : Q) → τ → Prog Z V (R x × τ)}
    (e : ∀ x s, H x (ι s) = (fun y => (y.1, ι y.2)) <$> h x s) (p : Prog Q R α) (s : σ) :
    p.serve H (ι s) = (fun r => (r.1, ι r.2)) <$> p.serve h s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih =>
    show H x (ι s) >>= _ = _ <$> (h x s >>= _)
    rw [e, bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun y => ih y.1 y.2)

theorem leaves_routed {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) {r : (x : Q) → Prog Z V (R x)} : Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind' (p := r x) fun y => ih y (h y)

/-! ## A draw inside a program, moved to its start -/
def Pulls (μ : PMF β) (p : Prog Q R α) (q : β → Prog Q R α) : Prop := p.Same (sample μ >>= q)
variable {μ : PMF β}
theorem Pulls.const (p : Prog Q R α) : Pulls μ p fun _ => p := (Prog.Same.sample_const μ p).symm
theorem Pulls.right (p : Prog Q R γ) {f : γ → Prog Q R α} {g : β → γ → Prog Q R α} (h : ∀ a, Pulls μ (f a) (g · a)) :
    Pulls μ (p >>= f) fun u => p >>= g u := (Prog.Same.right p h).trans (Prog.Same.sample_comm μ p g).symm
theorem Pulls.left {p : Prog Q R γ} {q : β → Prog Q R γ} (h : Pulls μ p q) (f : γ → Prog Q R α) :
    Pulls μ (p >>= f) fun u => q u >>= f := (Prog.Same.left h f).trans (.of_eq (LawfulMonad.bind_assoc ..))
theorem Pulls.ite {c : Prop} {_ : Decidable c} {p p' : Prog Q R α} {q q' : β → Prog Q R α} (h : Pulls μ p q) (h' : Pulls μ p' q') :
    Pulls μ (if c then p else p') fun u => if c then q u else q' u := by split_ifs <;> assumption
theorem Pulls.via {Q' : Type} {R' : Q' → Type} {p : Prog Q R α} {q : β → Prog Q R α} (h : Pulls μ p q)
    (r : (x : Q) → Prog Q' R' (R x)) : Pulls μ (p.via r) fun u => (q u).via r := Prog.Same.via h r
theorem Pulls.each {n : ℕ} {f : Fin n → Prog Q R α} {g : β → Fin n → Prog Q R α} (j : Fin n) (h : Pulls μ (f j) (g · j))
    (e : ∀ u i, i ≠ j → g u i = f i) : Pulls μ (each n f) fun u => each n (g u) := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    simp only [each_succ]
    cases j using Fin.cases with
    | zero => simp only [fun u i => e u (Fin.succ i) (Fin.succ_ne_zero i)]; exact h.left _
    | succ j =>
      simp only [fun u => e u 0 (Fin.succ_ne_zero j).symm]
      exact .right _ fun _ => (ih (f := fun i => f i.succ) (g := fun u i => g u i.succ) j h fun u i ne =>
        e u _ fun x => ne (Fin.succ_injective _ x)).left _

/-! ## The run from the honest keys -/
abbrev Dealer (G : Setting) := (G.Party → G.κ.EK) → G.Code (Option (Dealt G.r G.κ))
def hostOf (ek : G.Party → G.κ.EK) (d : Dealer G) :
    (x : Ora G.r G.κ ⊕ Req G) → State G → Prog (Ora G.r G.κ ⊕ Use G.r) (Apart G) (Reply G x × State G)
  | .inl z, s => (·, s) <$> call (R := Apart G) (.inl z)
  | .inr x, s => (answer ek d loadDealt x s).via apart
def runOf (A : Adversary G) (ek : G.Party → G.κ.EK) (d : Dealer G) : Prog (Ora G.r G.κ ⊕ Use G.r) (Apart G) Bool :=
  (A (shown ek)).serve (hostOf ek d) .start >>= fun r => (verdict r.1 r.2).via apart
theorem faked_chance (A : Adversary G) (caps) : ENNReal.ofReal ((aparted caps fun _ => loadDealt).chance A) =
    avg (unif (G.Party → Dig)) fun seeds => lazy apartLaw (runOf A (eks seeds) fun ek => deal own (caps ek) ek) (fun _ => none) true := by
  rw [aparted, chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  refine (bind_true ..).trans (congrArg _ (funext fun seeds => ?_))
  congr 2
  · funext z; cases z <;> rfl
  · refine (congrArg (· >>= _) (serve_embed (seeds, ·) (h := hostOf (eks seeds) _) (fun x s => ?_) _ _)).trans (bind_map_left ..)
    cases x <;> rfl

def isCoins : Ora G.r G.κ → Bool | .inr (.deal _ (.coins _)) => true | _ => false
theorem isCoins_le (z : Ora G.r G.κ) (h : isCoins z) : ofDealer z := by
  rcases z with _ | x <;> [cases h; cases x <;> first | rfl | cases h]
theorem deal_via {r r' : (z : Ora G.r G.κ) → Prog Q R z.Ans} (e : ∀ z, isCoins z = false → r z = r' z) {caps caps' ek}
    (h : ∀ i, (caps i).via r = (caps' i).via r') : (deal own caps ek).via r = (deal own caps' ek).via r' := by
  have q {δ : Type} {p : G.Code δ} (hp : p.Calls isCoins 0) : p.via r = p.via r' := via_quiet hp e
  have z (x : Point G.r G.κ) (hx : isCoins (G := G) (.inr x) = false) : (H x).Calls isCoins 0 := .call_zero hx 0
  have f (i) (l) : (firstPiece (own (G := G)) i l).Calls isCoins 0 := by
    induction l with
    | nil => trivial
    | cons n l ih =>
      refine zero_bind ?_ fun _ => .ite trivial ih
      unfold drawPiece; split
      · exact .map (z _ rfl)
      · exact zero_bind (z _ rfl) fun _ => .map (z _ rfl)
  have w (hd i s c) : (wrap (r := G.r) (κ := G.κ) hd i s c).via r = (wrap hd i s c).via r' :=
    q (zero_bind (z _ rfl) fun _ => zero_bind (z _ rfl) fun _ => trivial)
  have a : (own (G := G) .rho).via r = (own .rho).via r' := q (z _ rfl)
  have b (i j) : (own (G := G) (.key i j)).via r = (own (.key i j)).via r' := q (z _ rfl)
  have c (x) : (H (r := G.r) (κ := G.κ) (.expandA x)).via r = (H (.expandA x)).via r' := q (z _ rfl)
  have d (x) : (H (r := G.r) (κ := G.κ) (.parcel x)).via r = (H (.parcel x)).via r' := q (z _ rfl)
  simp only [deal, Common.via_ite, Common.via_bind, Common.via_each, Common.via_pure, h, w, a, b, c, d, fun i l => q (f i l)]

variable (j : G.Party) (real : Bool)
/-- The encapsulations when party `j` gets `c`, and honest parties below it get uniform keys. -/
def capsAt (c : G.κ.EK → G.Code (G.κ.CT × Key)) (ek : G.Party → G.κ.EK) (i : G.Party) : G.Code (G.κ.CT × Key) :=
  if i = j then c (ek j) else do
    let y ← encapsulate own ek i
    if i ∉ G.C ∧ i < j then (y.1, ·) <$> sample (unif Key) else pure y
def keyed (y : G.κ.CT × Key) : G.Code (G.κ.CT × Key) := if real then pure y else (y.1, ·) <$> sample (unif Key)
theorem run_plant (A : Adversary G) (ek) (v : Key) :
    (runOf A ek fun ek => deal own (capsAt j (fun e => G.κ.enc e <$> own (.coins j) >>= keyed real) ek) ek).via
      (plant (V := Apart G) (.inr (.coins j)) v) = runOf A ek fun ek => deal own (capsAt j (fun e => keyed real (G.κ.enc e v)) ek) ek := by
  have p (z : Ora G.r G.κ ⊕ Use G.r) (h : Sum.inr (Use.coins j) ≠ z) : plant (V := Apart G) (.inr (.coins j)) v z = call z := dif_neg h
  have e (z : Ora G.r G.κ) (h : isCoins z = false) : (apart z).via (plant (V := Apart G) (.inr (.coins j)) v) = apart z := by
    rcases z with y | x
    · exact (Common.via_call ..).trans (p _ nofun)
    · cases x with
      | deal b u => exact (Common.via_call ..).trans (p _ (by rintro ⟨⟩; cases h))
      | _ => exact (Common.via_call ..).trans (p _ nofun)
  have k (y) (r r' : (z : Ora G.r G.κ) → Prog _ (Apart G) z.Ans) : (keyed real y).via r = (keyed real y).via r' := by
    unfold keyed; split_ifs <;> rfl
  simp only [runOf, Common.via_bind, Common.via_serve, via_via]
  congr 1
  · congr 1; funext x s
    rcases x with z | x
    · exact (Common.via_map ..).trans (congrArg _ ((Common.via_call ..).trans (p _ nofun)))
    · rw [hostOf, hostOf, via_via]
      by_cases t : ∃ ek', x = .deal ek'
      · obtain ⟨ek', rfl⟩ := t
        simp only [answer, Common.via_ite, Common.via_map, Common.via_pure]
        rw [deal_via e fun i => ?_]
        have o (i) : (own (.coins i)).via (fun z => (apart z).via (plant (V := Apart G) (.inr (.coins j)) v)) =
            plant (V := Apart G) (.inr (.coins j)) v (.inr (.coins i)) := (Common.via_call ..).trans (Common.via_call ..)
        by_cases h : i = j
        · simp only [capsAt, if_pos h, Common.via_bind, Common.via_map, k _ _ apart, o]
          rw [plant, dif_pos rfl]; rfl
        · simp only [capsAt, if_neg h, encapsulate, Common.via_bind, Common.via_map, Common.via_ite, Common.via_pure,
            Common.via_sample, o]
          rw [p _ (by rintro ⟨⟩; exact h rfl)]; rfl
      · have h (ek') : x ≠ .deal ek' := fun h => t ⟨ek', h⟩
        rw [answer_dealer _ _ (fun _ => pure none) x s h, answer_dealer _ (fun ek => deal own _ ek) (fun _ => pure none) x s h]
        exact via_quiet (zero_answer isCoins_le _ (fun d i p => .of_le isCoins_le (zero_loadDealt d i p)) _ _) e
  · funext r; exact via_quiet (.of_le isCoins_le (zero_verdict ..)) e
/-- The challenge of party `j` from its coins and a uniform key. -/
def challenge (e : G.κ.EK) (v u : Key) : G.κ.CT × Key := ((G.κ.enc e v).1, if real then (G.κ.enc e v).2 else u)
theorem run_early (hj : j ∉ G.C) (A : Adversary G) (ek) (v : Key) :
    Pulls (unif Key) (runOf A ek fun ek => deal own (capsAt j (fun e => keyed real (G.κ.enc e v)) ek) ek)
      fun u => runOf A ek fun ek' => deal own (hybrid j (challenge real (ek j) v u) ek') ek' := by
  refine Pulls.left (Prog.Same.symm (serve_early (Trig := fun x _ => ∃ e, x = .inr (.deal e)) (Done := (·.asked))
    ⟨fun x s d => ?_, fun x s d t => ?_, fun x s d t => ?_⟩ _ _ (by simp [State.start]))) _
  · rcases x with z | x
    · exact ⟨fun _ => rfl, leaves_map' _ fun _ => d⟩
    · refine ⟨fun u => ?_, leaves_routed (answer_asked _ _ x s d)⟩
      cases x with
      | deal e => simp only [hostOf, answer, d, if_true]
      | _ => rfl
  · rcases x with z | x
    · exact ⟨fun _ => rfl, leaves_map' _ fun _ => d⟩
    · have h (e) : x ≠ .deal e := fun h => t ⟨e, congrArg _ h⟩
      exact ⟨fun u => congrArg (Prog.via apart) (answer_dealer _ _ _ x s h), leaves_routed (answer_fresh _ _ x s d h)⟩
  · obtain ⟨e, rfl⟩ := t
    simp only [hostOf, answer, if_neg d]
    refine ⟨Pulls.via (Pulls.left ?_ _) _, fun u => leaves_routed (leaves_map' (P := fun r : _ × State G => r.2.asked = true) _ fun _ => rfl)⟩
    unfold deal
    refine .ite (.right _ fun _ => .right _ fun _ => .ite (.right _ fun _ => .right _ fun _ => .left (.each j (.left ?_ _) ?_) _)
      (.const _)) (.const _)
    · simp only [capsAt, hybrid, if_true, merged, if_neg hj, keyed, challenge]
      cases real
      · exact .refl _
      · exact .const _
    · intro u i ne; simp only [capsAt, hybrid, if_neg ne]; rfl
end AllLive.Proof
