import MoulinMajority.Adaptive.Counted.Witness.Replies
import MoulinMajority.Adaptive.Counted.Witness.Script
import MoulinMajority.Adaptive.Counted.Witness.Shapes
import MoulinMajority.Adaptive.Counted.Witness.Whole
/-! # The game behind the front can be won -/
noncomputable section
set_option exponentiation.threshold 600
namespace MoulinMajority.Adaptive.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common Cost
open Cost.Data (code)
open Front
open MoulinMajority.Adaptive.Witness (large large_fit Path)
open MoulinMajority.Witness (hon numberedC)
open MoulinMajority.Witness.More (firstReplies)
variable {G : Setup}

theorem Tidy.mono {B B' : ℕ} (h : B ≤ B') : ∀ {z : Call G}, z.Tidy B → z.Tidy B'
  | .reply .., ⟨a, ⟨b, c, d, e, f, g, i, j, k, l⟩, m⟩ | .next .., ⟨a, ⟨b, c, d, e, f, g, i, j, k, l⟩, m⟩ => ⟨a, ⟨b, c, d, e, f, g, i, j, k.trans h, l.trans h⟩, m⟩
  | .sign .., ⟨a, b, c, d⟩ => ⟨a, b, c.trans h, d⟩
  | .start .., u | .abort _, u | .watch _, u | .h _, u | .a _, u | .tie .., u | .look, u | .fall _, u => u
theorem reached_path {B g} : ∀ {zs : List (Call G)} {n z z'}, (∀ x ∈ zs, x.Tidy B) → Front.Reached B n z → Path g z (zs.map Call.act) z' → ∃ n', Front.Reached B n' z'
  | [], _, _, _, _, h, .nil _ => ⟨_, h⟩
  | x :: _, _, _, _, t, h, .cons _ _ r y _ _ m p =>
    reached_path (fun u hu => t u (List.mem_cons_of_mem _ hu)) (.step x (r, y) h (t x List.mem_cons_self) ⟨g, m⟩) p
/-- The key generation of the one committee. -/
abbrev making : MoulinMajority.Task (large.static ∅) := .keygen 0
theorem making_ok : (making.up : Task large).Ok :=
  have all : (making.up : Task large).parties = univ := Adaptive.Witness.large_members
  ⟨subset_rfl, by rw [all]; exact ⟨Adaptive.Witness.Won.first, mem_univ _⟩, by rw [all]; exact (card_fin 128).ge, trivial⟩
theorem place_lt (j) : ((hon making).sort (· ≤ ·)).idxOf j < 2 ^ 256 := by
  have := (List.idxOf_le_length (a := j) (l := (hon making).sort (· ≤ ·))).trans ((length_sort _).le.trans (card_le_univ _))
  exact (this.trans (Fintype.card_fin 128).le).trans_lt (by norm_num)
open Adaptive.Witness.Won Moulin.Base.Four.Wit.Walk in
/-- Tidy moves make a key, 63 parties fall, and a short response wins. -/
theorem won_script : ∃ (zs : List (Call large)) (l : List (Party large)), let o : Win := .forged 0 [0] ⟨take 48 Chain.full, 0, fun _ => false⟩
    let p := (Adaptive.Witness.script o ((zs ++ l.map Call.fall).map Call.act)).serve Stand.answer .init
    (∀ z ∈ zs, z.Tidy 2 ∧ ¬ z.isOra ∧ ∀ j, z ≠ .fall j) ∧ (zs ++ l.map Call.fall).length ≤ 2 ^ 13 ∧ Leaves (fun r => #r.2.fallen = 63) p ∧
      ∃ z, Walk Chain.table p (o, z) ∧ ∀ all, Walk Chain.table (stock all false o z) true := by
  have lt (i) : numberedC making 0 i < 2 ^ 256 := (Nat.zero_add _).trans_lt (place_lt i)
  obtain ⟨xs, l, z₀, can, path, len, h⟩ := won_by rfl (fun _ => And.left) can_start
    (fun T δ => can_early (by decide) large_fit making_ok T δ (fun n => by simp only [firstReplies]; split_ifs <;> rfl) (fun n i => by
      simp only [firstReplies]; split_ifs <;> dsimp only <;> [split_ifs; skip] <;> first | exact lt i | exact Nat.two_pow_pos _) lt)
    fun g _ _ _ D o h => can_late (by decide) large_fit making_ok g _ D (fun j => outs_padded large_fit making_ok h j (o j) _) place_lt
  obtain ⟨zs, e, good⟩ := calls_of (xs := xs) fun x m => by obtain ⟨y, u, rfl⟩ := can x m; exact u.2
  obtain ⟨n, reach⟩ := reached_path (fun x m => (good x m).1) .init (e ▸ path)
  have acts : (zs ++ l.map Call.fall).map Call.act = xs.map .move ++ l.map .fall := by rw [List.map_append, e, List.map_map]; rfl
  exact ⟨zs, l, good, by rwa [← List.length_map Call.act, acts], acts ▸ h [0] fun y m u => absurd (u ▸ sessions_short large_fit reach y m) (by decide)⟩
open Shared.Gauss.Top Adaptive.Witness.Won in
theorem wins : Wins := by
  obtain ⟨zs, l, good, len, f, z, a, b⟩ := won_script
  set o : Win := .forged 0 [0] ⟨take 48 Chain.full, 0, fun _ => false⟩
  have size : (code o).size ≤ 2 ^ 16 := by
    have (σ : Sig) (h : σ.ct.length ≤ 48) : (code (0, 0, ([0] : Bytes), σ)).size ≤ 2 ^ 16 := by
      have := sig_size σ; have := nat_size (k := 0) one_pos
      simp only [pair_size, Met.bytes_size', List.length_singleton]; omega
    exact this _ (List.length_take_le ..)
  have brief (x : MoulinMajority.Counted.Caps) (hM : 2 ^ 13 ≤ x.M) (hB : 2 ^ 16 ≤ x.B) : Brief x fun _ => script o (zs ++ l.map .fall) :=
    brief_script (len.trans hM) (fun y m => (List.mem_append.1 m).elim
      (fun m => Tidy.mono (le_trans (by norm_num) hB) (good y m).1) fun m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; trivial) (size.trans hB)
  have run := front_script o (zs ++ l.map Call.fall)
  refine ⟨⟨zs, l, _, _, fun x m => (good x m).2, brief, by rw [EndsIn, run]; exact f, fun all => by rw [win, run]; exact chance_pos a (b all)⟩, ?_⟩
  have none : Law.Calls Call.isOra (script o (zs ++ l.map .fall)) 0 := script_calls _ _ _ _ (List.countP_eq_zero.2 fun y m =>
    (List.mem_append.1 m).elim (fun m => (good y m).2.1) fun m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; nofun).le
  generalize zs ++ l.map Call.fall = zs at brief none f a
  have s : (layered (.h []) (script o zs) : Quantum large).shadow = fun _ => script o (.h [] :: zs) := funext (layered_shadow _ _)
  have run' := front_script o (.h [] :: zs)
  refine ⟨layered (.h []) (script o zs), ⟨mass_one, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, after_caps _ _ none⟩⟩, ?_⟩
  rw [s]
  exact ⟨fun x hM hB => ⟨fun i => ⟨Nat.zero_le _, fun _ => (brief x hM hB).1 i⟩, fun i => ⟨⟨by simp [Call.Tidy], fun _ => by simpa [Call.Tidy] using ((brief x hM hB).2 i).1⟩,
      le_rfl, fun _ => ((brief x hM hB).2 i).2⟩⟩, by rw [EndsIn, run']; exact fun _ => f, fun all => by rw [win, run']; exact chance_pos (.ask a) (b all)⟩
end MoulinMajority.Adaptive.Counted.Witness
