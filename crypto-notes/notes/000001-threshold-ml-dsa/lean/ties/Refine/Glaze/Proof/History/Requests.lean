import Refine.Glaze.Proof.Passed
import Refine.Glaze.Statement.Past
/-! # A request that was read is the encoding of what was read -/
noncomputable section
namespace Refine.Glaze
open Rust Classical
open Common (Bytes Fq q)
open Mldsa (read)

theorem le_number (x : Bytes) : le x.length (number x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number x) / 256 = number x by omega, ih]
    congr 1
    exact Fin.ext (by simp)
theorem chunks_flatten (w n : ℕ) (b : Bytes) (h : b.length = n * w) :
    ((List.range n).map fun i => (b.drop (w * i)).take w).flatten = b := by
  have all : ∀ m, ((List.range m).map fun i => (b.drop (w * i)).take w).flatten = b.take (w * m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [List.range_succ, List.map_append, List.flatten_append, ih, Nat.mul_succ, List.take_add]; simp
  rw [all, List.take_of_length_le (by rw [h, Nat.mul_comm])]

namespace Parse
variable {s t : Bytes}
theorem take_eq {n x} (h : take n s = some (x, t)) : s = x ++ t := by
  obtain ⟨-, rfl, rfl⟩ := take_some.1 h
  simp
theorem num_eq {n y} (h : num n s = some (y, t)) : s = le n y ++ t := by
  obtain ⟨a, rfl, rfl⟩ := num_some.1 h
  have := le_number (s.take n)
  rw [List.length_take, min_eq_left a] at this
  rw [this, List.take_append_drop]
theorem many_eq {w n x} (h : many w n s = some (x, t)) : s = x.flatten ++ t := by
  unfold many at h
  obtain ⟨b, hb, rfl⟩ := map_some.1 h
  rw [chunks_flatten w n b (take_le hb).1]
  exact take_eq hb
theorem string_eq {x} (h : string s = some (x, t)) : s = le 4 x.length ++ x ++ t := by
  unfold string at h
  obtain ⟨a, u, ha, h⟩ := bind_some.1 h
  rw [num_eq ha, take_eq h, (take_le h).1, List.append_assoc]
theorem elements_eq {n x} (h : elements n s = some (x, t)) : s = putF x ++ t := by
  unfold elements at h
  obtain ⟨a, u, ha, h⟩ := bind_some.1 h
  split at h
  · rename_i lt
    obtain ⟨rfl, rfl⟩ := pure_some.1 h
    rw [many_eq ha, putF, List.flatMap_def, List.map_map, List.map_map]
    congr 2
    conv_lhs => rw [← List.map_id a]
    refine List.map_congr_left fun b hb => ?_
    have l := (many_shape ha).2.1 b hb
    show b = le 6 ((number b : ℕ) : F).val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt _ (List.mem_map_of_mem hb)), ← l, le_number]
  · cases (show (none : Option _) = _ from h)
theorem lists_of {w n x m} (h : (many w n).all m = .ok x) : Lists w n x m :=
  have g := all_ok.1 h
  ⟨(many_shape g).1, (many_shape g).2.1, by simpa using many_eq g⟩
end Parse

theorem ofFn_get (x : List F) (n : ℕ) (h : n ≤ x.length) : List.ofFn (fun j : Fin n => x[j.val]!) = x.take n :=
  List.ext_getElem (by simp [h]) fun i h1 h2 => by
    have : i < x.length := by simp at h1; omega
    simp [this]
theorem putF_append (x y : List F) : putF (x ++ y) = putF x ++ putF y := List.flatMap_append
theorem putFours_groups (n : ℕ) (x : List F) (h : x.length = 4 * n) :
    putFours ((List.range n).map fun k => four (x.drop (4 * k))) = putF x := by
  have all : ∀ m ≤ n, putFours ((List.range m).map fun k => four (x.drop (4 * k))) = putF (x.take (4 * m)) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.map_append, putFours, List.flatMap_append, ← putFours, ih (by omega), Nat.mul_succ, List.take_add,
        putF_append]
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [show List.ofFn (four (x.drop (4 * m))) = (x.drop (4 * m)).take 4 from ofFn_get _ 4 (by simp; omega)]
  rw [all n le_rfl, List.take_of_length_le h.le]
theorem putF3_three (x : List F) (h : x.length = 3) : putF3 (three x) = putF x := by
  rw [putF3, three, LinearEquiv.apply_symm_apply, ofFn_get x 3 h.ge, List.take_of_length_le h.le]

theorem openings_eq : ∀ {all : List Bytes} {x : List (F3 × Bytes)},
    all.mapM (Parse.all do pure (three (← Parse.elements 3), ← Parse.take 32)) = .ok x →
    x.length = all.length ∧ (∀ v ∈ x, v.2.length = 32) ∧ all.flatten = x.flatMap fun v => putF3 v.1 ++ v.2
  | [], x, h => by rw [List.mapM_nil, ex_pure] at h; simp [← h]
  | a :: all, x, h => by
    rw [List.mapM_cons] at h
    simp only [ex_bind, ex_pure] at h
    obtain ⟨v, hv, vs, h, rfl⟩ := h
    obtain ⟨l, w, e⟩ := openings_eq h
    rw [Parse.all_ok] at hv
    simp only [Parse.bind_some, Parse.pure_some] at hv
    obtain ⟨y, u, h1, z, u', h2, rfl, rfl⟩ := hv
    refine ⟨by simp [l], fun v hv => ?_, ?_⟩
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact (Parse.take_le h2).1
      · exact w v hv
    · rw [List.flatten_cons, List.flatMap_cons, e, Parse.elements_eq h1, Parse.take_eq h2, putF3_three y (Parse.elements_shape h1)]
      simp

variable {O : Outside} {Γ : Setting} {κ : Key} {p p' : Pool} {m seed out : Bytes}
theorem opens_all {made commits} (h : p.opens made commits = .ok ()) : ∀ l < p.set.length, made[l]! = commits[l]! := by
  unfold Pool.opens at h
  split at h
  · rename_i e
    intro l hl
    simpa using List.find?_eq_none.1 e l (List.mem_range.2 hl)
  · cases h
theorem secrets_told {l commits x} (h : p.secrets O l commits m = .ok x) : Unveiled O p l commits x m := by
  unfold Pool.secrets at h
  simp only [ex_bind, ex_pure] at h
  obtain ⟨_, h1, _, h2, rfl⟩ := h
  exact ⟨Parse.lists_of h1, fun i hi => by simpa [hi] using opens_all h2 i hi⟩

theorem echo_told (h : p.echo m = .ok (out, p')) : p.link = .started ∧ out = p.tossSecret ∧ Echoed p' p m ∧
    ∃ a b c, p' = { p with roots := a, tossCommits := b, checkCommits := c, link := .echoed } := by
  unfold Pool.echo at h
  split at h
  · simp only [ex_bind, need_ok, ex_pure, Prod.mk.injEq] at h
    obtain ⟨all, h1, -, h2, rfl, rfl⟩ := h
    exact ⟨‹_›, rfl, ⟨all, Parse.lists_of h1, rfl, rfl, rfl, h2⟩, _, _, _, rfl⟩
  · exact (ex_throw.1 h).elim
theorem tossed_told (h : (p.tossed O Γ m).Gives (out, p')) : p.link = .echoed ∧ ∃ x t,
    Unveiled O p "glaze/toss-commit" p.tossCommits x m ∧ Seeded O Γ p t x ∧ t.links = p.coins.map (·.link t.lambda) ∧
    out = putFours t.links ∧ p' = { p with link := .tossed t } := by
  unfold Pool.tossed at h
  split at h
  · simp only [run_bind, run_pure, run_except, run_option, Prod.mk.injEq] at h
    obtain ⟨x, h1, lambda, h2, rfl, rfl⟩ := h
    exact ⟨‹_›, x, ⟨_, lambda, _⟩, secrets_told h1, ⟨h2, rfl⟩, rfl, rfl, rfl⟩
  · exact (run_throw.1 h).elim
theorem openLinks_told (h : p.openLinks m = .ok (out, p')) : ∃ t links, p.link = .tossed t ∧ links.length = t.links.length ∧
    m = putFours links ∧ out = p.checkSecret ∧ p' = { p with link := .opened { t with links } } := by
  unfold Pool.openLinks at h
  split at h
  · simp only [ex_bind, ex_pure, Prod.mk.injEq] at h
    obtain ⟨all, h1, rfl, rfl⟩ := h
    have g := Parse.all_ok.1 h1
    refine ⟨_, _, ‹_›, by simp, ?_, rfl, rfl⟩
    rw [putFours_groups _ _ (Parse.elements_shape g)]
    simpa using Parse.elements_eq g
  · exact (ex_throw.1 h).elim
theorem check_told (h : (p.check O κ m seed).Gives (out, p')) : ∃ t y rho pad, p.link = .opened t ∧
    Unveiled O p "glaze/check-toss-commit" p.checkCommits y m ∧ Weighed O κ p t y rho pad ∧
    let share := checkShare p.coins t.lambda t.links rho + pad
    let salt := read (stream O.H "glaze/check-salt" [seed, p.id, two κ.id]) 0 32
    out = checkCommit O.H p.id κ.id share salt ∧ p' = { p with link := .committed t share salt out } := by
  unfold Pool.check at h
  split at h
  · simp only [run_bind, run_pure, run_except, run_option, Prod.mk.injEq] at h
    obtain ⟨y, h1, rho, h2, pad, h3, rfl, rfl⟩ := h
    exact ⟨_, y, rho, pad, ‹_›, secrets_told h1, ⟨h2, h3⟩, rfl, rfl⟩
  · exact (run_throw.1 h).elim
theorem settle_told (h : p.settle m = .ok (out, p')) : ∃ t share salt commit commits, p.link = .committed t share salt commit ∧
    Lists 64 p.set.length commits m ∧ commits[p.place]! = commit ∧ out = putF3 share ++ salt ∧
    p' = { p with link := .settling t commits } := by
  unfold Pool.settle at h
  split at h
  · simp only [ex_bind, need_ok, ex_pure, Prod.mk.injEq] at h
    obtain ⟨commits, h1, -, h2, rfl, rfl⟩ := h
    exact ⟨_, _, _, _, _, ‹_›, Parse.lists_of h1, h2, rfl, rfl⟩
  · exact (ex_throw.1 h).elim
theorem opened_told {t} (h : p.opened O m = .ok (t, 0)) : ∃ commits, p.link = .settling t commits ∧ SumToZero O p commits m := by
  unfold Pool.opened at h
  split at h
  · simp only [ex_bind, ex_pure, Prod.mk.injEq] at h
    obtain ⟨all, h1, x, h2, _, h3, rfl, h4⟩ := h
    obtain ⟨a, -, rfl⟩ := Parse.lists_of h1
    obtain ⟨l, w, e⟩ := openings_eq h2
    exact ⟨_, ‹_›, x, l.trans a, w, e, fun i hi => by simpa [hi] using opens_all h3 i hi, h4⟩
  · exact (ex_throw.1 h).elim

theorem admit_request {s : Signer} {id set blocks coins} (h : admit O Γ κ s m = .ok (id, set, blocks, coins)) :
    m = id ++ two set.length ++ (set.map two).flatten ++ two blocks := by
  unfold admit at h
  obtain ⟨⟨id', set', blocks'⟩, hp, h⟩ := ex_bind.1 h
  simp only [ex_bind, need_ok, orElse_ok, ex_pure, exists_const, Prod.mk.injEq] at h
  obtain ⟨-, -, -, -, -, held, -, -, -, rfl, rfl, rfl, -⟩ := h
  rw [Parse.all_ok] at hp
  simp only [Parse.bind_some, Parse.guard_some, Parse.pure_some, Prod.mk.injEq] at hp
  obtain ⟨_, _, a1, t, _, a2, _, _, ⟨-, rfl⟩, x, _, a3, n, _, a4, ⟨rfl, rfl, rfl⟩, rfl⟩ := hp
  have l := Parse.many_shape a3
  have e : (x.map number).map two = x := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id x]
    exact List.map_congr_left fun b hb => by show le 2 (number b) = b; rw [← l.2.1 b hb, le_number]
  rw [e, Parse.take_eq a1, Parse.num_eq a2, Parse.many_eq a3, Parse.num_eq a4, List.length_map, l.1]
  simp [two]
theorem commit_request {id b} (h : Parse.all (do pure (← Parse.take 32, ← Parse.num 2)) m = .ok (id, b)) : m = id ++ two b := by
  rw [Parse.all_ok] at h
  simp only [Parse.bind_some, Parse.pure_some, Prod.mk.injEq] at h
  obtain ⟨_, _, a1, _, _, a2, ⟨rfl, rfl⟩, rfl⟩ := h
  rw [Parse.take_eq a1, Parse.num_eq a2]; simp [two]
theorem reveal_request {n w id b M cms sums} (h : Parse.all (do
      pure (← Parse.take 32, ← Parse.num 2, ← Parse.string, ← Parse.many 64 n, ← Parse.take w)) m = .ok (id, b, M, cms, sums)) :
    m = id ++ two b ++ le 4 M.length ++ M ++ cms.flatten ++ sums := by
  rw [Parse.all_ok] at h
  simp only [Parse.bind_some, Parse.pure_some, Prod.mk.injEq] at h
  obtain ⟨_, _, a1, _, _, a2, _, _, a3, _, _, a4, _, _, a5, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ := h
  rw [Parse.take_eq a1, Parse.num_eq a2, Parse.string_eq a3, Parse.many_eq a4, Parse.take_eq a5]; simp [two]
theorem score_request {n id b seeds} (h : Parse.all (do pure (← Parse.take 32, ← Parse.num 2, ← Parse.many 32 n)) m =
    .ok (id, b, seeds)) : m = id ++ two b ++ seeds.flatten := by
  rw [Parse.all_ok] at h
  simp only [Parse.bind_some, Parse.pure_some, Prod.mk.injEq] at h
  obtain ⟨_, _, a1, _, _, a2, _, _, a3, ⟨rfl, rfl, rfl⟩, rfl⟩ := h
  rw [Parse.take_eq a1, Parse.num_eq a2, Parse.many_eq a3]; simp [two]
theorem prove_request {n id b k sent} (h : Parse.all (do
      pure (← Parse.take 32, ← Parse.num 2, ← Parse.num 2, ← Parse.elements n)) m = .ok (id, b, k, sent)) :
    m = id ++ two b ++ two k ++ putF sent := by
  rw [Parse.all_ok] at h
  simp only [Parse.bind_some, Parse.pure_some, Prod.mk.injEq] at h
  obtain ⟨_, _, a1, _, _, a2, _, _, a3, _, _, a4, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
  rw [Parse.take_eq a1, Parse.num_eq a2, Parse.num_eq a3, Parse.elements_eq a4]; simp [two]

end Refine.Glaze
