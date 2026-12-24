import Moulin.Counted.SoundTermAll
import Moulin.Counted.SoundTermGame
import MoulinMajority.Counted.Library
import MoulinMajority.Counted.Proof.Programs.Port
open Cost MoulinMajority.ManyKeys
noncomputable section
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Part
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common Quantum
open Cost.Data (code)
open Common (Nothing)
open scoped ENNReal
variable {G : Setup} {Q α β : Type} {R : Q → Type}

theorem inj_keys : Inj (Party G → Bytes) := inferInstance
theorem inj_reply : ∀ z : Counted.BlockCall G, Inj z.Reply
  | .h _ => inferInstanceAs (Inj Out) | .a _ => inferInstanceAs (Inj Mat) | .hash _ => inferInstanceAs (Inj Dig)
  | .g .. => inferInstanceAs (Inj Dig) | .prf .. => inferInstanceAs (Inj Dig)
  | .committee .. => inferInstanceAs (Inj (Option Bytes)) | .outside .. => inferInstanceAs (Inj (Option Bytes))
  | .start .. => inferInstanceAs (Inj (Option Bytes)) | .reply .. => inferInstanceAs (Inj (Option Bytes))
  | .abort _ => inferInstanceAs (Inj (Option Bytes)) | .sign .. => inferInstanceAs (Inj (Option Bytes))
  | .hedge .. => inferInstanceAs (Inj (Option Bytes))
theorem inj_ask {k : Kit G} : Inj (ManyKeys.Ask (ManyKeys.Hosts k)) := ⟨by
  rintro (i | ⟨i, c⟩) (j | ⟨j, d⟩) h
  · exact congrArg _ (Subtype.ext (Inj.out (α := Party G) (Val.pair.inj h).2))
  · cases (Val.pair.inj h).1
  · cases (Val.pair.inj h).1
  · have e := Inj.out (α := Party G × Bytes) (Val.pair.inj h).2
    obtain rfl : i = j := Subtype.ext (congrArg Prod.fst e)
    exact congrArg _ (congrArg Prod.snd e)⟩
theorem inj_forged : Inj Counted.Solution := inferInstance
theorem keys_sized {y : Party G → Bytes} {w : Val} (h : hostKeys y w) : sized (2 ^ 18 * G.n + 1) y w := by
  have e := listed_sized h
  obtain ⟨g, -, hg⟩ := h
  refine ⟨e, e ▸ (size_fun' (b := 2 ^ 17) fun i => (hg i).1 ▸ (hg i).2).trans (by omega)⟩

theorem close_draw [∀ x, Data (R x)] {ρ : ℕ} {ε : ℝ≥0∞} (l : PMF α) {f f' : α → Prog Q R β} (h : ∀ a, _root_.Cost.Close ρ ε (f a) (f' a)) :
    _root_.Cost.Close ρ ε (sample l >>= f) (sample l >>= f') := fun σ g s hρ φ hφ => by
  change avg (l.bind _) _ ≤ avg (l.bind _) _ + _
  rw [avg_bind', avg_bind', ← avg_add]
  exact avg_mono _ fun a _ => h a σ g s hρ φ hφ
theorem fixed_law (p : Prog Empty Nothing α) :
    fixed (fun _ => ()) p = (lawWith (fun x (_ : Unit) => (x.elim : PMF (Nothing x × Unit))) p ()).map Prod.fst := by
  induction p with
  | ret a => simp [fixed, lawWith, PMF.pure_map]
  | draw l k ih => simp only [fixed, lawWith, PMF.map_bind, ih]
  | ask x k ih => exact x.elim
theorem odds_near {ρ : ℕ} {ε : ℝ≥0∞} {e : ℝ} {p p' : Prog Empty Nothing Bool} (h : _root_.Cost.Close ρ ε p p') (he : ε ≤ .ofReal e) (h0 : 0 ≤ e) :
    odds p ≤ odds p' + e := by
  have eq (q : Prog Empty Nothing Bool) : fixed (fun _ => ()) q true =
      avg (lawWith (fun x (_ : Unit) => (x.elim : PMF (Nothing x × Unit))) q ()) fun r => if r.1 = true then 1 else 0 := by
    rw [fixed_law, PMF.map_apply, avg]
    exact tsum_congr fun r => by by_cases h : r.1 = true <;> simp [h, eq_comm]
  refine toReal_near' (PMF.coe_le_one _ _) ?_ he h0
  rw [eq, eq]
  exact h _ _ _ (fun x => x.elim) _ fun r => by split_ifs <;> simp
theorem mlwe_near {D D' : Mat × Vec 6 Fq → Prog Empty Nothing Bool} {ε : NNReal} {T : ℕ}
    (h : ∀ i, (code i).size ≤ 2 ^ 20 → _root_.Cost.Close (2 ^ 14) (ε * T) (D i) (D' i)) : Chain.mlwe D ≤ Chain.mlwe D' + 4 * ε * T := by
  have all (i : Mat × Vec 6 Fq) := h i ((size_matVec' i).trans (by norm_num))
  have s := slack_le' ε (le_refl T)
  have p : (0 : ℝ) ≤ ε * T := by positivity
  have one (l : PMF Pair) := close_draw (unif Mat) fun A => close_draw l fun x => all (A, image A x)
  have two := close_draw (unif (Mat × Vec 6 Fq)) all
  have e : Chain.mlwe D ≤ Chain.mlwe D' + 2 * (ε * T) := by
    unfold Chain.mlwe
    exact abs_near' (odds_near (one _) s p) (odds_near (one _).symm s p) (odds_near two s p) (odds_near two.symm s p)
  linarith
theorem target_near {D D' : Mat × Vec 6 Fq → Prog Bytes (fun _ => Out) Counted.Solution} {ε : NNReal} {T : ℕ}
    (h : ∀ i, (code i).size ≤ 2 ^ 20 → _root_.Cost.Close (2 ^ 14) (ε * T) (D i) (D' i)) :
    Shared.Gauss.selfTarget D ≤ Shared.Gauss.selfTarget D' + 4 * ε * T := by
  have all (i : Mat × Vec 6 Fq) := h i ((size_matVec' i).trans (by norm_num))
  have p : (0 : ℝ) ≤ ε * T := by positivity
  have e : Shared.Gauss.selfTarget D ≤ Shared.Gauss.selfTarget D' + ε * T :=
    Close.Pr' (ρ := 2 ^ 14) (close_draw _ fun i => (all i).bind' _) (by norm_num) (slack_le' ε (le_refl T)) p
  linarith
theorem cca_close {k : Kit G} (ok : k.Ok) (short : ∀ s, (k.K.gen s).1.length ≤ 4096)
    {D D' : (ManyKeys.Hosts k → Bytes) → Prog _ (Ask.Reply (ι := ManyKeys.Hosts k)) Bool}
    (h : ∀ y, (∀ j, (y j).length ≤ 4096) → (code y).size ≤ 2 ^ 20 + 2 ^ 16 * G.n → _root_.Cost.Close (2 ^ 14) 0 (D y) (D' y)) :
    cca k.K _ k.m D ≤ cca k.K _ k.m D' := by
  have bytes (z : Bytes) : (code z).size ≤ 8 * z.length + 2 := Nat.succ_le_succ (size_pack z).le
  have coins (c : Coins) : (code c).size ≤ 258 := (bytes (List.ofFn c)).trans (by rw [List.length_ofFn])
  have one (own : Bool) {X X' : (ManyKeys.Hosts k → Bytes) → Prog _ (Ask.Reply (ι := ManyKeys.Hosts k)) Bool}
      (h : ∀ y, (∀ j, (y j).length ≤ 4096) → (code y).size ≤ 2 ^ 20 + 2 ^ 16 * G.n → _root_.Cost.Close (2 ^ 14) 0 (X y) (X' y)) :
      (ManyKeys.game k.K _ k.m own).chance X ≤ (ManyKeys.game k.K _ k.m own).chance X' + 0 := by
    refine chance_near' (ρ := 2 ^ 14) (ε := 0) _ _ _ _ (fun y => (∀ j, (y j).length ≤ 4096) ∧ (code y).size ≤ 2 ^ 20 + 2 ^ 16 * G.n)
      (fun _ => True) (fun y hy => h y hy.1 hy.2) (fun y hy => ⟨?_, trivial⟩) (fun x s T _ r hr => ⟨trivial, ?_⟩) zero_le le_rfl
    · rw [lazyT_map] at hy
      obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      refine ⟨fun j => short _, (size_fun' (b := 32770) fun j => ?_).trans (by omega)⟩
      split_ifs
      · exact (bytes _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (short _)) 2)
      · exact (bytes []).trans (by simp)
    · rcases x with i | ⟨i, ct⟩
      · dsimp only at hr
        split_ifs at hr
        all_goals first
          | (rw [lazyT_map] at hr
             obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
             have a := bytes (k.K.enc (k.K.gen (s.1 i)).1 c.1.1).1
             rw [ok.2.2.2] at a
             change Nat.size 1 + 1 + ((code (_ : Bytes)).size + (code (_ : Coins)).size + 1) + 1 ≤ _
             rw [Nat.size_one]
             exact le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add a (coins _)) 1) _) 1) (by norm_num))
          | (rw [lazyT_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact (by decide : (num 0).size ≤ 2 ^ 14))
      · rw [lazyT_pure, PMF.mem_support_pure_iff] at hr; subst hr
        dsimp only
        split_ifs
        · exact (by decide : (num 0).size ≤ 2 ^ 14)
        · change Nat.size 1 + 1 + (code (_ : Coins)).size + 1 ≤ _
          rw [Nat.size_one]
          exact le_trans (Nat.add_le_add_right (Nat.add_le_add_left (coins _) _) 1) (by norm_num)
  have h' := fun y a b => (h y a b).symm
  exact (abs_near' (one true h) (one true h') (one false h) (one false h')).trans (by simp [cca])
end MoulinMajority.Counted.Programs.Part
