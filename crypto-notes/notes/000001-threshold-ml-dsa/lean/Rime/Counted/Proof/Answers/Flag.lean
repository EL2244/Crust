import Rime.Counted.Proof.Answers.Pat
import Rime.Counted.Proof.Answers.ShaRun
import Rime.Counted.Proof.Bytes.Sort
import Rime.Counted.Proof.Laws.Cell
open Cost Rime.Counted.Strings
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 7000
set_option maxRecDepth 4000
namespace Rime.Counted.Answers
open Classical Cost.Val Rime.Keygen
open Rime
open Common (Bytes)
open Rime.Encoding (le16 le64 bytes_length le64_length)
variable {x : Caps} {y : Bytes} {K n : ℕ}

theorem short_pack : short (pack y) K = if 8 * y.length + 1 ≤ K then pack y else 0 := by
  have e : pack y / 2 ^ K = 0 ↔ 8 * y.length + 1 ≤ K := by rw [Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _), ← Nat.size_le, size_pack]
  unfold short; split_ifs with a b b
  exacts [Nat.mod_eq_of_lt ((Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 a), absurd (e.1 a) b, absurd (e.2 b) a, rfl]
theorem pack_one {k} : pack y / 2 ^ (8 * k) = 1 ↔ y.length = k := by
  have a := @Nat.size_le (pack y) (8 * k); have b := @Nat.size_le (pack y) (8 * k + 1)
  rw [size_pack] at a b; rw [pow_succ] at b
  have := Nat.two_pow_pos (8 * k)
  rw [Nat.div_eq_iff this]
  generalize 2 ^ (8 * k) = m at *
  refine ⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩
  exacts [by have := b.2 (by omega); have := mt a.1 (by omega); omega, by have := mt a.2 (by omega); omega, by have := b.1 (by omega); omega]
theorem pb_mod (b : B n) : pb b % 2 ^ (8 * n) = body b.bytes := by rw [← pb_def]; simpa only [bytes_length] using pack_low b.bytes
theorem bytesAt_body (b : B n) : bytesAt n (body b.bytes) = b := by rw [← pb_mod, bytesAt_mod, bytesAt_pb]
theorem body_lt' (b : B n) : body b.bytes < 2 ^ (8 * n) := lit_ok (bytes_length b)
theorem body_eq' {a b : B n} : body a.bytes = body b.bytes ↔ a = b := ⟨fun e => by rw [← bytesAt_body a, e, bytesAt_body], fun e => e ▸ rfl⟩
theorem pb_opt {α : Type} {o : Option α} {f : α → B n} {c : B n} : (pb c = o.elim 0 fun z => pb (f z)) ↔ o.map f = some c := by
  cases o with
  | none => exact iff_of_false (by rw [pb_eq]; exact (Nat.add_pos_right _ (Nat.two_pow_pos _)).ne') nofun
  | some z => rw [Option.elim_some, pb_eq, pb_eq, Nat.add_right_cancel_iff, body_eq', Option.map_some, Option.some.injEq, eq_comm]
variable (r : x.ρ ∈ Rime.rows)
include r
theorem sort_iff {z : Ora x.T} (o : x.C.Own z) : x.C.sort y = z ↔ y = x.C.code z := ⟨fun e => e ▸ (Laws.code_sort x y).symm, fun e => e ▸ sort_code r o⟩
theorem is_coin {pid i c} : x.C.sort y = .h (.coin pid i c) ↔ y = x.C.code (.h (.coin pid i c)) :=
  sort_iff r ⟨trivial, (coin_has pid i c rfl).1.trans_lt (by decide)⟩
theorem is_rho {V c} : x.C.sort y = .h (.rho V c) ↔ y = x.C.code (.h (.rho V c)) :=
  sort_iff r ⟨trivial, (rho_has V c rfl).1.trans_lt (by have := (row_small r).1; omega)⟩
theorem is_key {k sid C} : x.C.sort y = .h (.pieceKey k sid C) ↔ y = x.C.code (.h (.pieceKey k sid C)) :=
  sort_iff r ⟨trivial, (key_has k sid C rfl).1.trans_lt (by decide)⟩
theorem is_deal {pid i j l} (h : l.length ≤ 6) : x.C.sort y = .h (.dealDigest pid i j l) ↔ y = x.C.code (.h (.dealDigest pid i j l)) :=
  sort_iff r ⟨trivial, (deal_has pid i j l rfl).1.trans_lt (by omega)⟩
theorem is_image {V i d} : x.C.sort y = .h (.image V i d) ↔ y = placed "rime/masked-65/dkg/image" V i d :=
  code_image V i d ▸ sort_iff r ⟨trivial, (placed_has (by decide) V i d (code_image V i d)).1.trans_lt (by decide)⟩
theorem is_cm {V i d} : x.C.sort y = .s (.commit V i d) ↔ y = placed "rime/masked-65/commit" V i d :=
  code_cm V i d ▸ sort_iff r ⟨trivial, (placed_has (by decide) V i d (code_cm V i d)).1.trans_lt (by decide)⟩
theorem cut_facts : 8 * 202 + 1 ≤ cutAt x.ρ.n ∧ 8 * (144 + 32 * x.ρ.n) + 1 ≤ cutAt x.ρ.n ∧ 8 * (164 + 32 * most x.ρ.n) + 1 ≤ cutAt x.ρ.n ∧ cutAt x.ρ.n ≤ 6657 ∧
    most x.ρ.n ≤ 6 := by
  obtain ⟨h1, h2⟩ := (pars_ok r).row
  generalize x.ρ.n = n at *; interval_cases n <;> decide
variable {d : Keygen.Data x.G} {gid : Option Dig} {set : Core.Cover} {g T : ℕ} {up sis : Bool} {σ : ℕ → ℕ}
  (O : Obeys (parted d gid g (short (pack y) 6657) T) (tabled d set) 0 (prog x.ρ.n up sis (pars x)) σ)
include O
theorem near {k} (hk : 8 * k + 1 ≤ cutAt x.ρ.n) (l : y.length = k) : σ 0 = pack y := by
  have := cut_facts r
  rw [e0 O, parted, short_pack, if_pos (by omega), short_pack, if_pos (by omega)]
theorem len_at {k} (hk : 8 * k + 1 ≤ cutAt x.ρ.n) : σ 0 / 2 ^ (8 * k) = 1 ↔ y.length = k := by
  refine ⟨fun e => ?_, fun l => by rw [near r O hk l, pack_one, l]⟩
  rw [e0 O, parted, short_pack] at e
  split_ifs at e
  · rw [short_pack] at e; split_ifs at e; exacts [pack_one.1 e, by simp at e]
  · simp [short] at e
theorem f1 : σ 1 ≠ 0 ↔ ∃ V c, x.C.sort y = .h (.rho V c) ∧ d.toss.map (·.1) = some (c x.W.h) := by
  have c := (cut_facts r).2.1
  rw [e1 O, len_at r O c, parted]
  refine ⟨fun ⟨l, h1, h2, h3⟩ => ?_, fun ⟨V, u, e, t⟩ => ?_⟩
  · rw [near r O c l] at h1 h2 h3
    obtain ⟨V, u, e⟩ := rho_of l h1 h2
    exact ⟨V, u, (is_rho r).2 e, pb_opt.1 (by rw [← h3, pb_eq, show (pars x).h = x.W.h from rfl, (rho_has V u e).2.2.2.2.2 x.W.h])⟩
  · have h := rho_has V u ((is_rho r).1 e)
    rw [near r O c h.1]; exact ⟨h.1, h.2.1, h.2.2.2.1, by rw [← pb_opt.2 t, pb_eq, show (pars x).h = x.W.h from rfl, h.2.2.2.2.2 x.W.h]⟩
theorem f2 : σ 2 ≠ 0 ↔ up ∧ ∃ V c z, x.C.sort y = .h (.rho V c) ∧ d.toss = some z ∧ c x.W.h = z.1 ∧ V = z.2.1 := by
  rw [e2 O, f1 r O, parted]
  refine and_congr_right fun _ => ⟨fun ⟨⟨V, c, e, t⟩, h⟩ => ?_, fun ⟨V, c, z, e, t, a, b⟩ => ⟨⟨V, c, e, by rw [t, a]; rfl⟩, ?_⟩⟩
  all_goals have f := rho_has V c ((is_rho r).1 e)
  · obtain ⟨z, t, a⟩ := Option.map_eq_some_iff.1 t
    rw [near r O (cut_facts r).2.1 f.1, f.2.2.1, t, Option.elim_some, pb_mod (n := 64), body_eq'] at h
    exact ⟨V, c, z, e, t, a.symm, h⟩
  · rw [near r O (cut_facts r).2.1 f.1, f.2.2.1, t, Option.elim_some, pb_mod (n := 64), b]
theorem f10 : σ 10 ≠ 0 ↔ ∃ pid c, x.C.sort y = .h (.coin pid x.W.h c) ∧ d.toss.map (·.1) = some c := by
  have c : 8 * 186 + 1 ≤ cutAt x.ρ.n := by have := (cut_facts r).1; omega
  rw [e10 O, len_at r O c, parted]
  refine ⟨fun ⟨l, h1, h2, h3⟩ => ?_, fun ⟨V, u, e, t⟩ => ?_⟩
  · rw [near r O c l] at h1 h2 h3
    obtain ⟨V, u, e⟩ := coin_of (i := x.W.h) l h1 h2
    exact ⟨V, u, (is_coin r).2 e, pb_opt.1 (by rw [← h3, (coin_has _ _ _ e).2.2.2.2])⟩
  · have h := coin_has _ _ _ ((is_coin r).1 e)
    rw [near r O c h.1]; exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.trans (pb_opt.2 t)⟩
theorem f11 : σ 11 ≠ 0 ↔ ∃ k sid, x.C.sort y = .h (.pieceKey k sid x.U) := by
  have c : 8 * 186 + 1 ≤ cutAt x.ρ.n := by have := (cut_facts r).1; omega
  rw [e11 O, len_at r O c]
  refine ⟨fun ⟨l, h1, h2, h3⟩ => ?_, fun ⟨k, u, e⟩ => ?_⟩
  · rw [near r O c l] at h1 h2 h3
    obtain ⟨k, u, e⟩ := key_of (C := x.U) l h1 h2 h3
    exact ⟨k, u, (is_key r).2 e⟩
  · have h := key_has _ _ _ ((is_key r).1 e)
    rw [near r O c h.1]; exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2⟩
def Dealt (y : Bytes) (pid : Dig) (j : Party x.G) (l : List Key) : Prop :=
  x.C.sort y = .h (.dealDigest pid x.dl j l) ∧ x.U ∈ sent (G := x.G) x.dl j ∧ l.length = (sent (G := x.G) x.dl j).length
theorem f13 (j : Party x.G) : σ (13 + j) ≠ 0 ↔ ∃ pid l, Dealt y pid j l := by
  have c := cut_facts r; have j5 : j.val < 5 := j.2.trans_le (row_small r).1
  have p := (pars_ok r).len j
  have en : (pars x).en j ↔ x.U ∈ sent (G := x.G) x.dl j := by simp [pars, partyOf, show j.val < x.ρ.n from j.2]
  have ln (h : x.U ∈ sent (G := x.G) x.dl j) : (pars x).len j = (sent (G := x.G) x.dl j).length := by
    have := List.length_pos_of_mem h; simp only [pars, partyOf, dif_pos (show j.val < x.ρ.n from j.2)]; exact max_eq_right this
  have k : 8 * (164 + 32 * (pars x).len j) + 1 ≤ cutAt x.ρ.n := by omega
  rw [e13 O j5, e12 O, len_at r O k, en, show 10 = 2 + 8 from rfl, two_slices (le16_len _) (le64_length _)]
  refine ⟨fun ⟨⟨_, h1, h2⟩, h, l, h3, h4⟩ => ?_, fun ⟨pid, l, e, h, q⟩ => ?_⟩
  · rw [near r O k l] at h1 h2 h3 h4
    obtain ⟨pid, z, q, e⟩ := deal_of (i := x.dl) (j := j) l h1 h2 h3 h4
    exact ⟨pid, z, (is_deal r (by omega)).2 e, h, q.trans (ln h)⟩
  · rw [← ln h] at q
    have f := deal_has _ _ _ _ ((is_deal r (by omega)).1 e)
    rw [q] at f; rw [near r O k f.1]
    exact ⟨⟨pack_ge (by omega), f.2.1, f.2.2.2.1⟩, h, f.1, f.2.2.2.2.1, f.2.2.2.2.2.1⟩
theorem f19 : σ 19 ≠ 0 ↔ ∃ pid j l, Dealt (x := x) y pid j l :=
  (e19 O).trans ⟨fun ⟨j, h, e⟩ => let ⟨p, l, q⟩ := (f13 r O ⟨j, h⟩).1 e; ⟨p, _, l, q⟩, fun ⟨p, j, l, q⟩ => ⟨j, j.2, (f13 r O j).2 ⟨p, l, q⟩⟩⟩
theorem party_at {s : String} (hs : s.length ≤ 26) (j : ℕ) : (σ 23 ≠ 0 ∧ slice (σ 0) 0 72 = body (headOf s 64)) ∧ slice (σ 0) 144 2 = body (le16 (j + 1)) ↔
    ∃ V d, y = placed s V j d := by
  have c := (cut_facts r).1
  rw [e23 O, len_at r O c]
  refine ⟨fun ⟨⟨⟨l, h1, h2⟩, h3⟩, h4⟩ => ?_, fun ⟨V, u, e⟩ => ?_⟩
  · rw [near r O c l] at h1 h2 h3 h4; exact placed_of hs l h3 h1 h4 h2
  · have h := placed_has hs _ _ _ e
    rw [near r O c h.1]; exact ⟨⟨⟨h.1, h.2.2.2.1, h.2.2.2.2.2.1⟩, h.2.1⟩, h.2.2.2.2.1⟩
theorem f24 (j : Party x.G) : σ 24 ≠ 0 ∧ slice (σ 0) 144 2 = body (le16 (j + 1)) ↔ ∃ V u, x.C.sort y = .h (.image V j u) := by
  simp only [e24 O, party_at r O (s := "rime/masked-65/dkg/image") (by decide), is_image r]
theorem f25 : σ 25 ≠ 0 ↔ up ∧ ∃ V j u, x.C.sort y = .s (.commit V j u) := by
  simp only [e25 O, is_cm r]
  refine and_congr_right fun _ => ⟨fun ⟨a, b, j, h, e⟩ => ?_, fun ⟨V, j, u, e⟩ => ?_⟩
  · obtain ⟨V, u, q⟩ := (party_at r O (by decide) j).1 ⟨⟨a, b⟩, e⟩; exact ⟨V, ⟨j, h⟩, u, q⟩
  · obtain ⟨⟨a, b⟩, q⟩ := (party_at r O (by decide) j).2 ⟨V, u, e⟩; exact ⟨a, b, j, j.2, q⟩
theorem f26 (j : Party x.G) : σ (26 + j) ≠ 0 ↔ up ∧ ∃ V u, x.C.sort y = .h (.image V j u) := by
  rw [e26 O (j.2.trans_le (row_small r).1), f24 r O, and_iff_left (show j.val < x.ρ.n from j.2)]
theorem f31 : σ 31 ≠ 0 ↔ ∃ V u z, x.C.sort y = .h (.image V x.dl u) ∧ d.image = some z ∧ d.si = some u := by
  rw [e31 O, ← and_assoc, show (pars x).ld = x.dl from rfl, f24 r O x.dl, parted, parted]
  refine ⟨fun ⟨⟨V, u, e⟩, a, b⟩ => ?_, fun ⟨V, u, z, e, a, b⟩ => ⟨⟨V, u, e⟩, by rw [a]; nofun, ?_⟩⟩
  all_goals have h := placed_has (by decide) _ _ _ ((is_image r).1 e)
  · rw [near r O (cut_facts r).1 h.1, h.2.2.2.2.2.2] at b
    cases q : d.image with
    | none => rw [q] at a; exact absurd rfl a
    | some z => exact ⟨V, u, z, e, rfl, by simpa using (pb_opt (f := id)).1 b⟩
  · rw [near r O (cut_facts r).1 h.1, h.2.2.2.2.2.2, b, Option.elim_some]
theorem f32 : σ 32 ≠ 0 ↔ ∃ u z, x.C.sort y = .h (.image z.1 x.dl u) ∧ d.image = some z ∧ d.si = some u := by
  rw [e32 O, f31 r O, parted]
  refine ⟨fun ⟨⟨V, u, z, e, a, b⟩, c⟩ => ?_, fun ⟨u, z, e, a, b⟩ => ⟨⟨_, u, z, e, a, b⟩, ?_⟩⟩
  all_goals have h := placed_has (by decide) _ _ _ ((is_image r).1 e)
  · rw [near r O (cut_facts r).1 h.1, h.2.2.1, a, Option.elim_some, pb_mod (n := 64), body_eq'] at c
    exact ⟨u, z, c ▸ e, a, b⟩
  · rw [near r O (cut_facts r).1 h.1, h.2.2.1, a, Option.elim_some, pb_mod (n := 64)]
theorem f33 : σ 33 ≠ 0 ↔ up ∧ (∃ V j u, x.C.sort y = .h (.image V j u)) ∧ σ 31 = 0 := by
  rw [e33 O]
  exact and_congr_right fun u => and_congr_left' ⟨fun ⟨j, h, e⟩ => let ⟨_, V, s, q⟩ := (f26 r O ⟨j, h⟩).1 e; ⟨V, _, s, q⟩,
    fun ⟨V, j, s, q⟩ => ⟨j, j.2, (f26 r O j).2 ⟨u, V, s, q⟩⟩⟩
theorem f42 : σ 42 ≠ 0 ↔ up ∧ ∃ V j u, x.C.sort y = .s (.commit V j u) ∧ gid = some V := by
  rw [e42 O, f25 r O, parted]
  refine and_congr_right fun t => ⟨fun ⟨⟨_, V, j, u, e⟩, c⟩ => ⟨V, j, u, e, ?_⟩, fun ⟨V, j, u, e, c⟩ => ⟨⟨t, V, j, u, e⟩, ?_⟩⟩
  all_goals have h := placed_has (by decide) _ _ _ ((is_cm r).1 e)
  · rw [near r O (cut_facts r).1 h.1, h.2.2.1, ← pb_eq V] at c; simpa using (pb_opt (f := id)).1 c
  · rw [near r O (cut_facts r).1 h.1, h.2.2.1, ← pb_eq V, c, Option.elim_some]
theorem f34 : σ 34 = if up ∧ y.length = 832 then (setOf x set y).elim 0 fun z => 2 * pack z + 1 else 0 := by
  rw [e34 O, parted, short_pack]
  by_cases l : y.length = 832
  · obtain ⟨b, rfl⟩ := of_len l
    rw [if_pos (show 8 * b.bytes.length + 1 ≤ 6657 by omega), tabled, pb_def, pb_mod (n := 832), bytesAt_body, if_congr (and_congr_right' (iff_of_true (pb_top b) l)) rfl rfl]
  · refine (if_neg ?_).trans (if_neg fun c => l c.2).symm
    rintro ⟨-, c⟩; split_ifs at c; exact l ((pack_one (k := 832)).1 c)
theorem f35 : σ 35 ≠ 0 ↔ up ∧ y.length = 832 ∧ setOf x set y ≠ none := by
  rw [e35 O, f34 r O, ← and_assoc]; split_ifs with c
  · cases setOf x set y <;> simp [c]
  · simp [c]
end Rime.Counted.Answers
