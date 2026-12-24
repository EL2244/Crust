import AllLive.Proof.Deal.CpaRun
import AllLive.Proof.Tools.Search
import AllLive.Proof.Sessions.Once
/-! # Loading: the games in which some honest parties take the dealt values, and the two rare events -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
open Rime (Key)
open scoped ENNReal
variable {G : Setting} {α : Type}

abbrev Sided (G : Setting) := Prog (Ora G.r G.κ ⊕ Use G.r) (Apart G)
def dealer₀ : Dealer G := fun ek => deal own (encapsulate own ek) ek
def loadHost (ek : G.Party → G.κ.EK) (loader : Dealt G.r G.κ → G.Party → Parcel G.r G.κ → G.Code (Option (Signer G.r))) :
    (x : Ora G.r G.κ ⊕ Req G) → State G → Sided G (Reply G x × State G)
  | .inl z, s => (·, s) <$> call (R := Apart G) (.inl z)
  | .inr x, s => (answer ek dealer₀ loader x s).via apart
def lastL (o : Output) (s : State G) : Sided G Bool := (verdict o s).via apart
def runL (A : Adversary G) (loader : Loader G) : Sided G Bool := sample (unif (G.Party → Dig)) >>= fun seeds =>
  (A (shown (eks seeds))).serve (loadHost (eks seeds) (loader seeds)) .start >>= fun r => lastL r.1 r.2
theorem runL_chance (A : Adversary G) (loader : Loader G) :
    ENNReal.ofReal ((aparted (encapsulate own) loader).chance A) = lazy apartLaw (runL A loader) (fun _ => none) true := by
  rw [aparted, chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  refine (bind_true ..).trans ((congrArg _ (funext fun seeds => ?_)).trans (bind_true ..).symm)
  congr 2
  · funext z; cases z <;> rfl
  · refine (congrArg (· >>= _) (serve_embed (seeds, ·) (h := loadHost (eks seeds) _) (fun x s => ?_) _ _)).trans (bind_map_left ..)
    cases x <;> rfl
/-- The parties in `F` read the digest of a parcel and take the dealt values, and the others open their parcels. -/
def mixed (F : Finset G.Party) : Loader G := fun seeds d i p =>
  if i ∈ F then H (.parcel p) >>= fun _ => loadDealt d i p else load d.record i (G.κ.gen (seeds i)).2 p

/-! ## A failed decapsulation -/
def Fails (s : Dig) (v : Key) : Prop := G.κ.dec (G.κ.gen s).2 (G.κ.enc (G.κ.gen s).1 v).1 ≠ (G.κ.enc (G.κ.gen s).1 v).2
def failRun (j : G.Party) : Sided G Bool := do
  let seeds ← sample (unif (G.Party → Dig)); let v ← call (R := Apart G) (.inr (.coins j)); pure (decide (Fails (G := G) (seeds j) v))
theorem fail_le (j : G.Party) : lazy apartLaw (failRun j) (fun _ => none) true = .ofReal G.κ.fails := by
  have e : lazy apartLaw (failRun j) (fun _ => none) true =
      mean (unif (G.Party → Dig)) fun seeds => mean (unif Key) fun v => ind (Fails (G := G) (seeds j) v) := by
    refine (bind_true ..).trans (congrArg (mean _) (funext fun seeds => (bind_true ..).trans (congrArg (mean _) (funext fun v => ?_))))
    show PMF.pure _ true = _
    by_cases f : Fails (G := G) (seeds j) v <;> simp [ind, f]
  rw [e, redrawn_unif (U := fun _ : G.Party => Dig) j, mean_bind]
  simp only [mean_map, update_self, mean_const]
  rw [← mean_unif_prod fun x : Dig × Key => ind (Fails (G := G) x.1 x.2), Kem.fails, ENNReal.ofReal_toReal, PMF.toOuterMeasure_apply]
  · exact tsum_congr fun x => by by_cases f : Fails (G := G) x.1 x.2 <;> simp [ind, Set.indicator, Fails] at f ⊢ <;> simp [f]
  · rw [PMF.toOuterMeasure_apply]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.tsum_le_tsum fun x => Set.indicator_le_self _ _ x).trans_eq (PMF.tsum_coe _))

/-! ## A second parcel -/
/-- The parcel of the honest party `j`, which no key of a corrupt party changes. -/
def honestParcel (seeds : G.Party → Dig) (j : G.Party) : G.Code (Parcel G.r G.κ) := do
  let rho ← own .rho
  let x ← each G.r.N fun i => firstPiece own i (List.finRange 32)
  let keys ← each G.r.N fun i => each G.r.N fun j => own (.key (min i j) (max i j))
  let t := image (← H (.expandA rho)) (∑ i, (x i).getD 0)
  encapsulate own (eks seeds) j >>= wrap ⟨rho, high t, low t⟩ j (pack ((x j).getD 0), keys j)
def watchAt (P : Parcel G.r G.κ) : Ora G.r G.κ ⊕ Use G.r → Bool | .inl (.inr (.parcel p)) => decide (p ≠ P) | _ => false
def rareAt (d : Key) : (z : Ora G.r G.κ ⊕ Use G.r) → Set (Apart G z) | .inl (.inr (.parcel _)) => {d} | _ => ∅
def searchRun (A : Adversary G) (F : Finset G.Party) (j : G.Party) : Sided G Bool := do
  let seeds ← sample (unif (G.Party → Dig))
  let P ← (honestParcel seeds j).via apart
  let d ← call (R := Apart G) (.inl (.inr (.parcel P)))
  let r ← (A (shown (eks seeds))).serve (logHost isOra (watchAt P) (loadHost (eks seeds) (mixed F seeds))) (.start, [])
  logLast (watchAt P) (rareAt d) lastL r.1 r.2

def isParcel : Ora G.r G.κ → Bool | .inr (.parcel _) => true | _ => false
theorem none_H (x : Point G.r G.κ) (h : isParcel (G := G) (.inr x) = false := by rfl) : (H x).Calls isParcel 0 := .call_zero h 0
theorem none_fips (y) : (fips (r := G.r) (κ := G.κ) y).Calls isParcel 0 := .call_zero rfl 0
theorem none_first (i l) : (firstPiece (own (G := G)) i l).Calls isParcel 0 := by
  induction l with
  | nil => trivial
  | cons n l ih =>
    refine zero_bind ?_ fun _ => .ite trivial ih
    unfold drawPiece; split
    · exact .map (none_H _)
    · exact zero_bind (none_H _) fun _ => .map (none_H _)
theorem none_wrap (hd i s c) : (wrap (r := G.r) (κ := G.κ) hd i s c).Calls isParcel 0 :=
  zero_bind (none_H _) fun _ => zero_bind (none_H _) fun _ => trivial
theorem none_groupOf (rec) : (groupOf (r := G.r) (κ := G.κ) rec).Calls isParcel 0 :=
  zero_bind (none_H _) fun _ => zero_bind (none_H _) fun _ => trivial
theorem none_honest (seeds j) : (honestParcel (G := G) seeds j).Calls isParcel 0 :=
  zero_bind (none_H _) fun _ => zero_bind (zero_each fun _ => none_first ..) fun _ =>
    zero_bind (zero_each fun _ => zero_each fun _ => none_H _) fun _ => zero_bind (none_H _) fun _ =>
      zero_bind (.map (none_H _)) fun _ => none_wrap ..
theorem few_answer (ek F seeds) (x : Req G) (s) : (answer ek dealer₀ (mixed F seeds) x s).Calls isParcel (effort G.r) := by
  have z {p : G.Code (x.Rep × State G)} (h : p.Calls isParcel 0) : p.Calls isParcel (effort G.r) := h.mono (Nat.zero_le _)
  cases x <;> rw [answer]
  · refine .ite trivial (.map (.ite (.bind_le (a := 0) (b := G.r.N * 1 + 0) (none_H _) (fun _ => .bind_le (a := 0)
      (zero_each fun _ => none_first ..) (fun _ => .ite (.bind_le (a := 0) (zero_each fun _ => zero_each fun _ => none_H _) (fun _ =>
        .bind_le (a := 0) (none_H _) (fun _ => .bind_le (a := 0) (zero_each fun _ => zero_bind (.map (none_H _)) fun _ => none_wrap ..)
          (fun _ => .bind (.each fun _ => .call_one _) fun _ => .pure _ 0) (Nat.zero_add _).le) (Nat.zero_add _).le) (Nat.zero_add _).le)
        trivial) (Nat.zero_add _).le) (by unfold effort; omega)) trivial))
  · split <;> [skip; trivial]
    refine .ite (.map (.mono (a := 1 + 0) ?_ (by unfold effort; omega))) trivial
    exact .ite (.bind (.call_one _) fun _ => .ite (.map (none_groupOf _)) trivial) (.bind (.call_one _) fun _ => .ite
      (zero_bind (none_H _) fun _ => .ite (zero_bind (none_H _) fun _ => .ite (.map (none_groupOf _)) trivial) trivial) trivial)
  all_goals refine z ?_; split <;> [skip; trivial]
  · refine .ite (fun _ => zero_bind (p := commit _ _) ?_ fun _ => trivial) trivial
    unfold commit
    refine zero_bind ?_ fun _ => zero_bind ?_ fun _ => zero_bind ?_ fun _ => zero_bind (zero_each fun _ => .map ?_) fun _ =>
      zero_bind (zero_each fun _ => ?_) fun _ => trivial <;> exact none_H _
  · exact .ite (.map (.ite (zero_bind (Prog.Calls.digest (k := 0) none_fips ..) fun _ => zero_bind (none_H _) fun _ => trivial) trivial)) trivial
  · refine .map (zero_bind (zero_each fun _ => none_H _) fun _ => .ite (zero_bind (zero_each fun _ => zero_each fun _ => none_H _) fun _ =>
      zero_bind (zero_each fun _ => ?_) fun _ => zero_bind (none_H _) fun _ => zero_bind (zero_each fun _ => .map (none_H _)) fun _ =>
        zero_bind (none_H _) fun _ => trivial) trivial)
    exact zero_bind (zero_each fun _ => .map (none_fips _)) fun _ => zero_bind (zero_each fun _ => .map (none_fips _)) fun _ => trivial
  · refine .map (.ite (.map (zero_each fun k => ?_)) trivial)
    split
    · exact .ite (.map (zero_bind (zero_each fun _ => .ite trivial (.map (none_H _))) fun _ => trivial)) trivial
    · trivial
theorem watch_apart (P) (z : Ora G.r G.κ) : (apart z).Calls (watchAt (G := G) P) (1 * (isParcel z).toNat) := by
  rcases z with y | x
  · exact .call_zero rfl _
  · cases x with
    | parcel p => exact .call_one _
    | _ => exact .call_zero rfl _
theorem search_bound {A : Adversary G} {v : Gains} {M : ℕ} (hv : v.Bounds isOra A) (hs : Sends isOra A M) (F j) :
    lazy apartLaw (searchRun A F j) (fun _ => none) true ≤ .ofReal (max 0 (v.search 1 (mine G M) (1 / 2 ^ 256))) := by
  have w {n : ℕ} {β : Type} (P) {p : G.Code β} (h : p.Calls isParcel n) : Law.Calls (watchAt P) (p.via apart) n := by
    simpa only [one_mul] using (Prog.Calls.via (watch_apart P) h).law
  rw [searchRun, lazy_after_sample, bind_true]
  refine mean_le _ fun seeds _ => ?_
  rw [lazy_bind, bind_true]
  refine mean_le _ fun y hy => ?_
  have free (p : Parcel G.r G.κ) : y.2 (.inl (.inr (.parcel p))) = none :=
    lazyT_keeps apartLaw (c := Sum.elim isParcel fun _ => false) (Prog.Calls.via (g := apart) (k := 1) (fun z => by
      rcases z with _ | x <;> [skip; cases x] <;> first | exact .call_zero rfl _ | exact .call_one _) (none_honest seeds j)) _ y hy _ rfl
  refine (congrArg (fun p : PMF Bool => p true) (lazy_ask_none _ (free _))).trans_le ((bind_true ..).trans_le (mean_le _ fun d _ => ?_))
  refine search_le apartLaw isOra (watchAt y.1) (rareAt d) (fun z hz => ?_) (fun x s m => ?_) (fun x s m => ?_) (fun o s => ?_)
    (by positivity) (fun z hz => ?_) hv hs _ _
  · rcases z with (_ | x) | _ <;> try cases hz
    cases x <;> try cases hz
    exact (@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simpa [watchAt] using hz) _ _).trans (free _)
  · rcases x with z | x
    · exact ⟨.inl z, id, rfl⟩
    · cases m
  · rcases x with z | x
    · exact absurd rfl m
    · exact w _ (few_answer ..)
  · refine w _ (.mono ?_ (Nat.zero_le _))
    unfold verdict; split
    · exact zero_bind (none_H _) fun _ => zero_bind (Prog.Calls.accepts (k := 0) none_fips ..) fun _ => trivial
    · trivial
  · rcases z with (_ | x) | _ <;> try cases hz
    cases x <;> try cases hz
    show (unif Key).toOuterMeasure {d} ≤ _
    rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num
end AllLive.Proof
