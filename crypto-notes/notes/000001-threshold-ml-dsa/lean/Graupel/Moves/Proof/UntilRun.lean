import Common.Hops.Proof.On
import Graupel.Moves.Proof.UntilDoors
/-! # Across resharing under adaptive corruption: the real and the hidden stores along a whole run -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Finset Function Common Common.Hop
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {Z σ α : Type} {R : Z → Type} (F : Prims E L kem.CT) {v v' : Vault L kem}
  {l : List (Mark L kem.CT)} {T : Plain kem} {H : Spots L kem}

/-- The hidden stores with their ledger. -/
def ledgered (x : Door L kem) (s : Vault L kem × List (Mark L kem.CT)) :
    Prog (Spot L kem.CT) Spot.Ans (x.Reply × Vault L kem × List (Mark L kem.CT)) :=
  (fun r => (r.1, r.2, ledger F s.2 s.1 r.2 x r.1)) <$> stores F (tabled call) x s.1
theorem run_alike {G : (z : Z) → Plain kem → PMF (R z × Plain kem)} {rd : Key → (x : PrfIn kem.CT) → Prog Z R x.Ans}
    (hG : ∀ k x T, lawWith G (rd k x) T = ro (fun z : Key × PrfIn kem.CT => z.2.dist) (k, x) T) (p : Prog (Door L kem) Door.Reply α)
    (f : Fits v T v' l H) : Coupled (fun r r' => Covers r'.1.2.2 r.1.2.log ∧ (Calm r'.1.2.2 → r.1.1 = r'.1.1)) 1 0
      (lawWith G (p.serve (stores F (means rd fun _ _ => rd)) v) T) (lawWith (ro Spot.law) (p.serve (ledgered F) (v', l)) H) := by
  induction p generalizing v v' l T H with
  | ret a => exact .pure ⟨f.1, fun _ => rfl⟩
  | draw q k ih => exact coupled_bind (.refl q) fun b _ e => e ▸ ih b f
  | ask x k ih =>
    rw [Prog.ask_eq, serve_seq, serve_seq, serve_call, serve_call, lawWith_seq, lawWith_seq, ledgered, lawWith_map, PMF.bind_map]
    refine coupled_bind (door_alike F hG x f) fun ⟨⟨y, w⟩, T'⟩ ⟨⟨y', w'⟩, H'⟩ ⟨e, f'⟩ => ?_
    by_cases c : Calm (ledger F l v' w' x y')
    · obtain rfl : y = y' := e c
      exact ih y f'
    · refine coupled_all fun r i r' i' => ?_
      have a := lawWith_serve_inv (Inv := fun u _ => w.log ⊆ u.log)
        (fun x s t j r m => List.Subset.trans j (stores_sub F _ _ x s t r m)) _ (List.Subset.refl _) r i
      have b := lawWith_serve_inv (Inv := fun u _ => ledger F l v' w' x y' <:+ u.2) (fun x s t j r m => by
        obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 m; exact j.trans (List.suffix_append ..)) _ (List.suffix_refl _) r' i'
      exact ⟨(f'.1.bad c b).mono a, fun z => absurd (z.suffix b) c⟩
theorem lawWith_closed (G : (z : Z) → σ → PMF (R z × σ)) (p : Closed α) (t : σ) : lawWith G (closed p) t = (fixed (fun _ => ()) p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x => exact x.elim
theorem twins_none {a b : List (Hashed E L)} (i : a ⊆ b) (z : twins F b = none) : twins F a = none :=
  List.find?_eq_none.2 fun x m => List.find?_eq_none.1 z x (List.pair_mem_product.2 ((List.pair_mem_product.1 m).imp (@i _) (@i _)))
/-- The run on hidden keys, up to the verdict. -/
def hiddenLaw (B : (Seat L → kem.EK) → Prog (Door L kem) Door.Reply Bool) := (fixed (fun _ => ()) (rings L kem)).bind fun k =>
  lawWith (ro Spot.law) ((B k.1).serve (ledgered F) (.first k.1 k.2, [])) fun _ => none
theorem play_mean {I Q β τ : Type} {R' : Q → Type} (G : (z : Z) → σ → PMF (R z × σ)) (p : Closed β) (g : β → I × τ)
    (h : (x : Q) → τ → Prog Z R (R' x × τ)) (fin : α → τ → Bool) (A : I → Prog Q R' α) (t : σ) :
    (lawWith G (play (g <$> closed p) h (fun a s => pure (fin a s)) A) t).map Prod.fst true =
      mean (fixed (fun _ => ()) p) fun k => mean (lawWith G ((A (g k).1).serve h (g k).2) t) fun r => ind (fin r.1.1 r.1.2) := by
  have e (q : PMF Bool) : q true = mean q fun b => ind b := by simp [mean]
  simp only [e, play, mean_lawWith_seq, mean_lawWith_map, lawWith_closed, mean_map, mean_lawWith_pure]
theorem lazy_ro (ν : (z : Z) → PMF (R z)) (p : Prog Z R α) (T : Tab R) : lazy ν p T = (lawWith (ro ν) p T).map Prod.fst := lazy_eq_lawWith ν p T
/-- The host of a game's private oracles. -/
def raising (ν : (z : Z) → PMF (R z)) (z : Empty ⊕ Z) (T : Tab R) : PMF (Two Nothing R z × Tab R) := lawWith (ro ν) (raise (call z)) T
theorem chance_raising {I Q : Type} {R' : Q → Type} (ν : (z : Z) → PMF (R z)) (f h l) (A : I → Prog Q R' α) :
    Game.chance ⟨σ, Z, R, ν, f, h, l⟩ A = ((lawWith (raising ν) (play (f ()) h l A) fun _ => none).map Prod.fst true).toReal := by
  rw [chance_eq, lazy_ro, Game.play]
  simp only [raise]
  rw [← via_play, lawWith_via]
  congr 4; funext z T; rw [raising, raise, via_call]
theorem hidden_chance (fin : Bool → List (Mark L kem.CT) → Prop) (B) :
    (hidden F fin).chance B = (mean (hiddenLaw F B) fun r => ind (fin r.1.1 r.1.2.2)).toReal := by
  rw [hidden, chance_on, lazy_ro, play_mean, hiddenLaw, mean_bind]
  simp only [decide_eq_true_eq]; rfl
theorem honest_chance (B) : (honest F).chance B = (mean (fixed (fun _ => ()) (rings L kem)) fun k =>
    mean (lawWith (raising fun z : Key × PrfIn kem.CT => z.2.dist) ((B k.1).serve (stores F (means (fun k x => call (Sum.inr (k, x)))
      fun _ _ k x => call (Sum.inr (k, x)))) (.first k.1 k.2)) fun _ => none) fun r => ind (r.1.1 && (twins F (records r.1.2.log)).isNone)).toReal := by
  rw [honest, real, chance_raising, play_mean]
/-- **The real and the hidden stores answer alike until a rare event or a clash.** -/
theorem until_hop : Until := fun E L kem F B _ => by
  rw [honest_chance, good, clashing, hidden_chance, hidden_chance, hidden_chance,
    ← ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _),
    ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨mean_ind_ne_top _ _, mean_ind_ne_top _ _⟩) (mean_ind_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨mean_ind_ne_top _ _, mean_ind_ne_top _ _⟩, mean_ind_ne_top _ _⟩) ?_
  rw [← mean_add, ← mean_add, hiddenLaw, mean_bind]
  refine mean_mono _ fun k _ => ?_
  have f : Fits (.first k.1 k.2) (fun _ => none) (.first k.1 k.2) [] fun _ => none :=
    ⟨fun _ _ s => by simp at s, fun _ => ⟨rfl, ⟨by simp [Vault.first], by simp [Vault.first], by simp, by simp⟩, nofun, fun _ n => absurd rfl n⟩⟩
  refine le_of_le_of_eq (run_alike F (G := raising _) (fun k x T => (lawWith_call ..).trans (lawWith_call ..)) (B k.1) f _ _
    (fun _ => ind_le_one _) ?_) ((add_zero _).trans (one_mul _))
  rintro r r' ⟨a, b⟩
  by_cases w : r.1.1 ∧ twins F (records r.1.2.log) = none
  swap; · rw [ind_neg (by simpa using w)]; exact zero_le
  refine (ind_le_one _).trans ?_
  by_cases c : Calm r'.1.2.2
  · exact le_trans (ind_pos ⟨b c ▸ w.1, c.lucky, c.clash⟩).ge (le_self_add.trans le_self_add)
  obtain ⟨e, t, s, c, o⟩ := first_off c
  by_cases u : Lucky t e
  · exact le_trans (ind_pos ⟨e, t, s, u, c.clash, c.lucky⟩).ge le_add_self
  refine le_trans (ind_pos ⟨e, t, s, o.resolve_left u, fun z => (ever_cons.1 z).elim u c.lucky, twins_none F (fun y m => ?_) w.2⟩).ge
    (le_add_self.trans le_self_add)
  simp only [records, List.mem_filterMap] at m ⊢
  obtain ⟨y', ⟨e', m, z⟩, z'⟩ := m
  refine ⟨y', ?_, z'⟩
  split at z' <;> cases z'
  split at z <;> cases z
  obtain ⟨p, q, z⟩ := List.append_of_mem m
  have i : _ :: q <:+ e :: t := ⟨p, z.symm⟩
  exact a _ q (i.trans s) (c.suffix (List.suffix_cons_iff.1 i |>.elim (fun j => (List.cons.inj j).2 ▸ List.suffix_refl _)
    fun j => (List.suffix_cons ..).trans j))
end Graupel.Reshare.Moves
