import Rime.Counted.Proof.Answers.Key
import Rime.Counted.Proof.Library.Programs.LawValue
open Cost Rime.Counted.Strings Rime.Encoding
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 7000
set_option maxRecDepth 4000
namespace Rime.Counted.Answers
open Classical Cost.Val Function Common Rime.Keygen
open Rime
open Common (Bytes Out Prog)
open Rime.Encoding (le16 le64 bytes_length le64_length)
open Rime.Counted.Library.Programs (Returns)
variable {x : Caps} {Q' : Type} {R' : Q' → Type} {A : (z : Q') → R' z → Prop} (F : (p : Piece) → p.Ans x.L) (up sis : Bool) (s : Seen x) (y : Bytes)

def longAt (k : Val) : B x.L := F (.long k)
def levels (o : B x.L) : ℕ → ℕ := sig (hashOf F) (partsOf sis s y o) (tabled s.d s.set) 0 (prog x.ρ.n up sis (pars x)) fun _ => 0
def altV (σ : ℕ → ℕ) : ℕ := let c := pb (longAt F (keyV (spec x.ρ.n up (pars x)) σ))
  if up ∧ σ 42 ≠ 0 ∧ cellOf s (σ 48) (σ 49) % 2 ≠ 0 then cellOf s (σ 48) (σ 49) / 2 else if σ 38 ≠ 0 then σ 39 else if σ 32 ≠ 0 then imageOf s.d
  else if σ 41 ≠ 0 then if σ 40 = 0 then c else σ 43 + hiV c 512 else 0
def outV (σ : ℕ → ℕ) (o : B x.L) : B x.L := bytesAt x.L (lowV σ (altV F up s σ) (spec x.ρ.n up (pars x)).cuts + highV σ (pb o) (spec x.ρ.n up (pars x)).cuts)
def join (k : ℕ) (c o : B x.L) : B x.L := fun i => if i.val < k then c i else o i
def onto (p : Bytes) (o : B x.L) : B x.L := fun i => p.getD i (o i)
variable {F up sis s y}
theorem play_value {av tv} : ∀ (l : List Line) D σ, Returns A F (play (digP (x := x) (R' := R')) av tv D l σ) (sig (hashOf F) av tv D l σ)
  | [], _, _ => .ret
  | e :: l, D, σ => .bind (a := e.val (hashOf F) av tv σ) (by
    cases e with
    | set => exact .ret
    | dig => simp only [Line.play, Line.val]; split_ifs; exacts [.own .ret, .ret]) (play_value l _ _)
theorem ret_ite {α : Type} {c : Prop} {i j : Decidable c} {p q : Low x R' α} {a b : α} (h : Returns A F p a) (h' : Returns A F q b) :
    Returns A F (@ite _ c i p q) (@ite _ c j a b) := by
  by_cases e : c; exacts [by rwa [if_pos e, if_pos e], by rwa [if_neg e, if_neg e]]
theorem thin_value {below : Bytes → Low x R' Out} (h : levels F up sis s y (F (.str y)) 36 = 0) :
    Returns A F (thinOf up sis s below y) (outV F up s (levels F up sis s y (F (.str y))) (F (.str y))) := by
  suffices ∀ σ : ℕ → ℕ, σ 36 = 0 → Returns A F (altOn up s (pb <$> below y) σ) (altV F up s σ) from
    Returns.bind (.own .ret) (Returns.bind (play_value ..) (Returns.bind (Returns.bind (this _ h) .ret) .ret))
  intro σ h
  have rest : Returns A F (restP (spec x.ρ.n up (pars x)) σ (imageOf s.d) (pb <$> below y) (cellP (spec x.ρ.n up (pars x)) σ longP))
      (if σ 38 ≠ 0 then σ 39 else if σ 32 ≠ 0 then imageOf s.d else if σ 41 ≠ 0 then if σ 40 = 0 then pb (longAt F (keyV (spec x.ρ.n up (pars x)) σ))
        else σ 43 + hiV (pb (longAt F (keyV (spec x.ρ.n up (pars x)) σ))) 512 else 0) := by
    refine ret_ite .ret (ret_ite .ret ?_)
    rw [if_neg (not_not.2 (show σ (spec x.ρ.n up (pars x)).fB = 0 from h))]
    exact ret_ite (.own .ret) .ret
  unfold altOn altV altP; cases up
  · simpa using rest
  · simp only [if_true, true_and]; exact ret_ite .ret rest
variable (r : x.ρ ∈ Rime.rows) {σ : ℕ → ℕ} {o : B x.L} {T : ℕ}
  (O : Obeys (parted s.d s.gid (pb o % 2 ^ 512) (short (pack y) 6657) T) (tabled s.d s.set) 0 (prog x.ρ.n up sis (pars x)) σ)
include r O
theorem cut_cases (P : ℕ → ℕ → Prop) : (∀ c ∈ (spec x.ρ.n up (pars x)).cuts, P c.1 c.2) ↔ P 37 2048 ∧ P 25 (cmCut x) ∧ P 1 768 ∧ P 50 512 ∧ P 22 256 ∧
    if up then ∀ j : Party x.G, P (26 + j) (padBits (pars x) j) else P 31 (padBits (pars x) x.dl) := by
  cases up <;> simp [spec, or_imp, forall_and, and_assoc, pars]
  exact fun _ _ _ _ _ => ⟨fun a j => a j j.2, fun a j h => a ⟨j, h⟩⟩
theorem out_cut {l k : ℕ} (m : (l, 8 * k) ∈ (spec x.ρ.n up (pars x)).cuts) (h : σ l ≠ 0) (e : ∀ c ∈ (spec x.ρ.n up (pars x)).cuts, σ c.1 ≠ 0 → c.2 = 8 * k) :
    outV F up s σ o = bytesAt x.L (altV F up s σ % 2 ^ (8 * k) + hiV (pb o) (8 * k)) := by rw [outV, cuts_one ⟨_, m, h⟩ e]
omit r O in
theorem join_eq (k : ℕ) (c o : B x.L) : bytesAt x.L (pb c % 2 ^ (8 * k) + hiV (pb o) (8 * k)) = join k c o := by rw [splice, bytesAt_pb]; rfl
theorem no_set (h : ∀ u, x.C.sort y ≠ .f u) (t : T = if sis ∧ typed x y then 1 else 0) : σ 35 = 0 ∧ σ 36 = 0 ∧ σ 37 = 0 := by
  have a : σ 35 = 0 := not_not.1 fun c => ((f35 r O).1 c).2.2 (if_neg (h y))
  have b : σ 36 = 0 := not_not.1 fun c => by
    obtain ⟨u, v, -⟩ := (e36 O).1 c
    rw [parted, t, if_pos ⟨u, (typed_sort r y).2 (h y)⟩] at v; cases v
  exact ⟨a, b, not_not.1 fun c => ((e37 O).1 c).elim (· a) (· b)⟩
variable (t : T = if sis ∧ typed x y then 1 else 0)
include t
theorem out_coin {pid c} (e : x.C.sort y = .h (.coin pid x.W.h c)) (h : s.d.toss.map (·.1) = some c) :
    outV F up s σ o = join 64 (longAt F (shownKey 2 pid 0 [])) o := by
  obtain ⟨n35, n36, n37⟩ := no_set r O (by rw [e]; nofun) t
  have y10 := (f10 r O).2 ⟨pid, c, e, h⟩
  have f := coin_has _ _ _ ((is_coin r).1 e); have s0 := near r O (by have := (cut_facts r).1; omega) f.1
  have n : σ 1 = 0 ∧ σ 2 = 0 ∧ σ 21 = 0 ∧ σ 22 = 0 ∧ σ 25 = 0 ∧ σ 31 = 0 ∧ σ 32 = 0 ∧ σ 33 = 0 ∧ σ 42 = 0 ∧ ∀ j : Party x.G, σ (26 + j) = 0 := by
    simp only [← not_ne_iff (b := 0), f1 r O, f2 r O, f21 r O, f22 r O, f25 r O, f31 r O, f32 r O, f33 r O, f42 r O, f26 r O, Dealt, e]; simp
  have n9 : σ 9 = 0 := not_not.1 fun c => ((e9 O).1 c).2.1 n.2.1
  have n38 := (e38 O).not; have n40 := (e40 O).not; have y41 := e41 O
  rw [out_cut r O (l := 50) (k := 64) (by simp [spec]) ((e50 O).2 (.inl y10)) ((cut_cases r O fun l b => σ l ≠ 0 → b = 8 * 64).2 (by simp [n, n37])), ← join_eq, altV,
    key_eq (t := 2) (a := pid) (m := 0) (b := []) (by simp [e44 O, y10]) (by simp [e45 O, n, s0, f, pb_eq]) (by simp_all [e46 O]) (by simp_all [e47 O]; rfl)]
  simp_all
theorem out_key {a sid m} (e : x.C.sort y = .h (.pieceKey a sid x.U)) (h : Keygen.named (s.d.box x.T) a = some m) :
    outV F up s σ o = join 32 (longAt F (shownKey 5 sid m [])) o := by
  obtain ⟨n35, n36, n37⟩ := no_set r O (by rw [e]; nofun) t
  have y22 := (f22 r O).2 ⟨a, sid, m, e, h⟩; have s20 := key_seed r O e
  have f := key_has _ _ _ ((is_key r).1 e); have s0 := near r O (by have := (cut_facts r).1; omega) f.1
  have n : σ 1 = 0 ∧ σ 2 = 0 ∧ σ 21 = 0 ∧ σ 10 = 0 ∧ σ 25 = 0 ∧ σ 31 = 0 ∧ σ 32 = 0 ∧ σ 33 = 0 ∧ σ 42 = 0 ∧ ∀ j : Party x.G, σ (26 + j) = 0 := by
    simp only [← not_ne_iff (b := 0), f1 r O, f2 r O, f21 r O, f10 r O, f25 r O, f31 r O, f32 r O, f33 r O, f42 r O, f26 r O, Dealt, e]; simp
  have n9 : σ 9 = 0 := not_not.1 fun c => ((e9 O).1 c).2.1 n.2.1
  have n38 := (e38 O).not; have n40 := (e40 O).not; have y41 := e41 O; have n50 := (e50 O).not
  rw [out_cut r O (l := 22) (k := 32) (by simp [spec]) y22 ((cut_cases r O fun l b => σ l ≠ 0 → b = 8 * 32).2 (by simp_all)), ← join_eq, altV,
    key_eq (t := 5) (a := sid) (m := m) (b := []) (by simp [e44 O, y22, n]) (by simp [e45 O, n, y22, s0, f, pb_eq]) (by simp [e46 O, n, y22, s20, h])
      (by simp_all [e47 O]; rfl)]
  simp_all
theorem out_deal {pid j l m} (e : Dealt (x := x) y pid j l) (h : (l[slot (G := x.G) x.U x.dl j]?).bind (Keygen.named (s.d.box x.T)) = some m) :
    outV F up s σ o = join 64 (longAt F (shownKey 4 pid (8 * m + j) (flat (l.set (slot (G := x.G) x.U x.dl j) 0)))) o := by
  obtain ⟨n35, n36, n37⟩ := no_set r O (by rw [e.1]; nofun) t
  have y21 := (f21 r O).2 ⟨pid, j, l, m, e, h⟩
  obtain ⟨lt, s0, s18, s20, one⟩ := deal_facts r O e
  rw [List.getElem?_eq_getElem lt, Option.bind_some] at h
  have f := deal_has _ _ _ _ (e.1 ▸ (Laws.code_sort x y).symm)
  have n : σ 1 = 0 ∧ σ 2 = 0 ∧ σ 22 = 0 ∧ σ 10 = 0 ∧ σ 25 = 0 ∧ σ 31 = 0 ∧ σ 32 = 0 ∧ σ 33 = 0 ∧ σ 42 = 0 ∧ ∀ j : Party x.G, σ (26 + j) = 0 := by
    simp only [← not_ne_iff (b := 0), f1 r O, f2 r O, f22 r O, f10 r O, f25 r O, f31 r O, f32 r O, f33 r O, f42 r O, f26 r O, e.1]; simp
  have n9 : σ 9 = 0 := not_not.1 fun c => ((e9 O).1 c).2.1 n.2.1
  have n38 := (e38 O).not; have n40 := (e40 O).not; have y41 := e41 O
  have j5 : j.val < 5 := j.2.trans_le (row_small r).1
  have k4 : σ 47 = pack (flat (l.set (slot (G := x.G) x.U x.dl j) 0)) := by
    rw [e47 O, if_neg (not_not.2 n.2.1), if_neg (not_not.2 n.1), if_pos y21, s0, f.2.2.2.2.2.2, ← hole l _ lt]
    refine Nat.sub_eq_of_eq_add (congrArg _ (Eq.symm ?_))
    refine picks_one ⟨_, List.mem_map_of_mem (List.mem_range.2 j.2), (f13 r O j).2 ⟨pid, l, e⟩⟩ ?_
    simp only [List.forall_mem_map, List.mem_range, yes_var]
    intro i hi h; rw [one i hi h, ← s18]; rfl
  rw [out_cut r O (l := 50) (k := 64) (by simp [spec]) ((e50 O).2 (.inr y21)) ((cut_cases r O fun l b => σ l ≠ 0 → b = 8 * 64).2 (by simp [n, n37])), ← join_eq, altV,
    key_eq (t := 4) (a := pid) (m := 8 * m + j) (by simp [e44 O, y21, n]) (by simp [e45 O, n, s0, f, pb_eq])
      (by rw [e46 O, if_pos y21, s20, h, s0, f.2.2.2.2.1, body_le16 (by omega)]; simp only [Option.elim_some]; omega) k4]
  simp only [n, n35, n9, ne_eq, not_true, false_or, or_self, not_false_eq_true, iff_true, not_not, y21, true_or, or_true] at n38 n40 y41
  simp [n, n38, n40, y41]
theorem rho_facts {V c} (e : x.C.sort y = .h (.rho V c)) (h : s.d.toss.map (·.1) = some (c x.W.h)) : σ 1 ≠ 0 ∧ σ 0 = pack y ∧
    (σ 35 = 0 ∧ σ 10 = 0 ∧ σ 40 = 0 ∧ σ 32 = 0 ∧ σ 42 = 0 ∧ σ 21 = 0 ∧ σ 22 = 0 ∧ σ 31 = 0) ∧ σ 41 ≠ 0 ∧
    outV F up s σ o = bytesAt x.L (altV F up s σ % 2 ^ (8 * 96) + hiV (pb o) (8 * 96)) := by
  obtain ⟨n35, n36, n37⟩ := no_set r O (by rw [e]; nofun) t
  have y1 := (f1 r O).2 ⟨V, c, e, h⟩
  have n : σ 21 = 0 ∧ σ 22 = 0 ∧ σ 10 = 0 ∧ σ 25 = 0 ∧ σ 31 = 0 ∧ σ 32 = 0 ∧ σ 33 = 0 ∧ σ 42 = 0 ∧ ∀ j : Party x.G, σ (26 + j) = 0 := by
    simp only [← not_ne_iff (b := 0), f21 r O, f22 r O, f10 r O, f25 r O, f31 r O, f32 r O, f33 r O, f42 r O, f26 r O, Dealt, e]; simp
  have n40 := (e40 O).not; have n50 := (e50 O).not
  exact ⟨y1, near r O (cut_facts r).2.1 (rho_has V c ((is_rho r).1 e)).1, by simp_all, (e41 O).2 (.inl y1),
    out_cut r O (l := 1) (by simp [spec]) y1 ((cut_cases r O fun l b => σ l ≠ 0 → b = 8 * 96).2 (by simp_all))⟩
theorem out_rho {V c z} (e : x.C.sort y = .h (.rho V c)) (h : s.d.toss = some z) (k : c x.W.h = z.1) (v : ¬ (up ∧ V = z.2.1)) :
    outV F up s σ o = join 96 (longAt F (shownKey 3 V 0 (flat (List.ofFn (update c x.W.h 0))))) o := by
  obtain ⟨y1, s0, n, y41, out⟩ := rho_facts (F := F) r O t e (by rw [h, k]; rfl)
  have f := rho_has V c ((is_rho r).1 e)
  have n2 : σ 2 = 0 := not_not.1 fun q => by
    obtain ⟨u, V', c', z', a, b, -, d⟩ := (f2 r O).1 q
    cases e.symm.trans a; cases h.symm.trans b; exact v ⟨u, d⟩
  have n9 : σ 9 = 0 := not_not.1 fun c => ((e9 O).1 c).2.1 n2
  have n38 : σ 38 = 0 := not_not.1 fun c => ((e38 O).1 c).elim (· n9) (· n.1)
  have k4 : σ 47 = pack (flat (List.ofFn (update c x.W.h 0))) := by
    have u : List.ofFn (update c x.W.h 0) = (List.ofFn c).set x.W.h 0 := List.ext_getElem (by simp) fun i _ _ => by
      simp only [List.getElem_ofFn, List.getElem_set, update_apply, Fin.ext_iff, eq_comm]
    rw [e47 O, if_neg (not_not.2 n2), if_pos y1, s0, f.2.2.2.2.1, u, ← hole _ x.W.h (by simp), parted, h, Option.elim_some, pb_mod (n := 32), ← k, List.getElem_ofFn]
    exact Nat.add_sub_cancel ..
  rw [out, ← join_eq, altV, key_eq (t := 3) (a := V) (m := 0) (by simp [e44 O, y1, n, n2]) (by simp [e45 O, n, n2, s0, f, pb_eq]) (by simp [e46 O, n]) k4]
  simp [n, n38, y41]
variable (D : Digs (hashOf F) up (pars x) σ) (hh : Honest (G := x.G) x.W.h)
include D hh
theorem out_kept {c z} (u : up) (e : x.C.sort y = .h (.rho z.2.1 c)) (h : s.d.toss = some z) (k : c x.W.h = z.1)
    (m : ∀ j, if Honest j then j ≠ x.W.h → c j = z.2.2.1 j else digsOf F (s.d.pid.getD 0) c j = z.2.2.2 j) :
    outV F up s σ o = onto (s.d.rho₀.bytes ++ s.d.sid₀.bytes) o := by
  obtain ⟨y1, s0, n, y41, out⟩ := rho_facts (F := F) r O t e (by rw [h, k]; rfl)
  have y9 := (f9 r O D ((f2 r O).2 ⟨u, _, c, z, e, h, k, rfl⟩) e h hh).2 m
  have l : (s.d.rho₀.bytes ++ s.d.sid₀.bytes).length = 96 := by rw [List.length_append, bytes_length, bytes_length]
  rw [out]; refine splice_bytes _ o l ?_
  rw [altV, if_neg (by simp [n]), if_pos ((e38 O).2 (.inl y9)), e39 O, if_pos u, if_pos y9, parted, parted, pb_mod (n := 32), pb_mod (n := 64), ← Nat.mod_eq_of_lt (lit_ok l),
    body_append, bytes_length]
theorem out_toss {c z} (u : up) (e : x.C.sort y = .h (.rho z.2.1 c)) (h : s.d.toss = some z) (k : c x.W.h = z.1)
    (m : ¬ ∀ j, if Honest j then j ≠ x.W.h → c j = z.2.2.1 j else digsOf F (s.d.pid.getD 0) c j = z.2.2.2 j) :
    outV F up s σ o = join 96 (longAt F (shownKey 6 0 0 (flat (List.ofFn fun j => if Honest j ∧ j ≠ x.W.h then c j else 0) ++
      digs (List.ofFn (digsOf F (s.d.pid.getD 0) c))))) o := by
  obtain ⟨y1, s0, n, y41, out⟩ := rho_facts (F := F) r O t e (by rw [h, k]; rfl)
  have f := rho_has _ c ((is_rho r).1 e)
  have y2 := (f2 r O).2 ⟨u, _, c, z, e, h, k, rfl⟩
  have n9 : σ 9 = 0 := not_not.1 (mt (f9 r O D y2 e h hh).1 m)
  have n38 : σ 38 = 0 := not_not.1 fun c => ((e38 O).1 c).elim (· n9) (· n.1)
  have c1 := cat_body (σ := σ) (av := parted s.d s.gid (pb o % 2 ^ 512) (short (pack y) 6657) T) (tv := tabled s.d s.set) (fun j : Party x.G => if Honest j ∧ j ≠ x.W.h then c j else 0)
    (fun j => .ite (flag ((pars x).cor j || j = (pars x).h)) (.lit 0 0) (coinAt j)) fun j => by
      have cr : (pars x).cor j ↔ ¬ Honest j := by simp [pars, partyOf, show j.val < x.ρ.n from j.2, Honest]
      have : ((pars x).cor j || j = (pars x).h) ↔ ¬ (Honest j ∧ j ≠ x.W.h) := by
        rw [Bool.or_eq_true, cr, decide_eq_true_eq, not_and_or, not_not]; exact or_congr_right Fin.val_inj
      rw [val_ite, yes_flag, this]; split_ifs
      exacts [by rw [coinAt, val_fld, s0, f.2.2.2.2.2 j], body_zero.symm]
  have c2 := cat_body (σ := σ) (av := parted s.d s.gid (pb o % 2 ^ 512) (short (pack y) 6657) T) (tv := tabled s.d s.set) (digsOf F (s.d.pid.getD 0) c)
    (fun j => .var (4 + j)) (digs_at r O D y2 e)
  have k4 : σ 47 = pack (flat (List.ofFn fun j => if Honest j ∧ j ≠ x.W.h then c j else 0) ++ digs (List.ofFn (digsOf F (s.d.pid.getD 0) c))) := by
    rw [e47 O, if_pos y2, pack_append, pack_eq (digs _), digs_len, flat_len', List.length_ofFn, List.length_ofFn, ← mul_assoc, ← mul_assoc]
    exact congrArg₂ (fun a b => a + (b + 2 ^ (512 * x.ρ.n)) * 2 ^ (256 * x.ρ.n)) c1 c2
  rw [out, ← join_eq, altV, key_eq (t := 6) (a := (0 : Dig)) (m := 0) (by simp [e44 O, y2, n]) (by rw [e45 O, if_pos y2, pb_eq, body_zero, Nat.zero_add]) (by simp [e46 O, n]) k4]
  simp [n, n38, y41]
end Rime.Counted.Answers
