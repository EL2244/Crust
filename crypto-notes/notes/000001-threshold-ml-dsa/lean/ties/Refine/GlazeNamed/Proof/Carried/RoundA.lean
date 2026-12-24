import Refine.GlazeNamed.Proof.Carried.RoundBase
/-! # Pool2, Pool4 and Pool6 -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
variable {Y : Setup} {g : Y.Tables} {dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G} (K : Calls Y) {i : Party Y.ρ} {S : Finset (Party Y.ρ)}
  {B : Order Y.G}

theorem carried_some {φ t id B} {x : Request} {P : In₂ Y.G → Prop} {y : Y.Input}
    (d : carried φ t i S id B x = (anyOf P).map (·, fun _ => none)) (e : carried φ t i S id B x = some y) : P y.1 ∧ y.2 = fun _ => none := by
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 (d ▸ e)
  exact ⟨anyOf_some hz, rfl⟩
theorem carried_none {φ t id B} {x : Request} {P : In₂ Y.G → Prop}
    (d : carried φ t i S id B x = (anyOf P).map (·, fun _ => none)) (e : carried φ t i S id B x = none) (y) : ¬ P y :=
  anyOf_none (Option.map_eq_none_iff.1 (d ▸ e)) y
theorem noDraw_members {α : Type} (S : Finset (Party Y.ρ)) (d : α) (f : Party Y.ρ → Calls₂ Y.G α) (h : ∀ j, Common.NoDraw (f j)) :
    Common.NoDraw (forMembers (Γ := Y.G) S d f) := noDraw_each _ _ fun j => by split <;> [exact h j; trivial]
theorem run_lift {α : Type} (x : Except Abort α) : (x : Run α).run = some x := rfl
theorem err_of {α : Type} {x : Except Abort α} (h : ∀ a, x ≠ .ok a) : ∃ e, (x : Run α).run = some (.error e) := by
  cases x with
  | error e => exact ⟨e, rfl⟩
  | ok a => exact (h a rfl).elim
theorem strs_parse {n} (f : Party Y.ρ → Fin n → Fin 256) {c} (hc : c = S.card) :
    (Parse.many n c).all (across (G := Y.G) S fun j => str (f j)).flatten = .ok (across (G := Y.G) S fun j => str (f j)) :=
  Honest.all_many (by rw [across_length, hc]) fun b hb => by obtain ⟨j, -, rfl⟩ := mem_across.1 hb; simp

theorem round_settle (hi : i ∈ S) (m : Bytes) : RoundStep K g dealt i S B (.settle m) fun _ p => (p.settle m : Except _ _) := by
  refine ⟨fun _ _ => rfl, fun t s id h r mm seed z _ _ rs sz _ => ⟨fun e p L => err_of fun ⟨out, p'⟩ w => ?_, fun y e => ?_⟩⟩
  · obtain ⟨_, _, _, _, commits, -, ⟨n, wl, rfl⟩, -⟩ := settle_told w
    obtain ⟨f, rfl⟩ := exists_strs (G := Y.G) (S := S) (n.trans L.card) wl
    exact carried_none rfl e (.pool6 id f) ⟨⟨rfl, rfl⟩, trivial⟩
  obtain ⟨y, os⟩ := y
  obtain ⟨⟨c, -⟩, rfl⟩ := carried_some rfl e
  cases y <;> try exact c.elim
  obtain ⟨rfl, rfl⟩ := c
  rename_i id f
  refine ⟨Bool.false_ne_true, rfl, _, rfl, fun z => if_neg (by simp [z]), fun p L => ?_⟩
  have st := L.step
  have lk := L.link
  split
  · rename_i w
    refine err_of fun ⟨out, p'⟩ w' => ?_
    obtain ⟨_, _, _, _, commits, hl, ⟨n, wl, e'⟩, o, -⟩ := settle_told w'
    have := Honest.all_many n wl
    rw [← e', strs_parse f L.card] at this
    cases this
    rw [hl] at st lk
    rw [(L.at hi).get, ← lk.2.2.2.2, str_inj] at o
    rw [if_pos ⟨st, o⟩] at w; cases w
  · rename_i w
    split at w <;> cases w
    rename_i c
    cases hl : p.link <;> rw [hl] at st lk <;> dsimp only at st <;> try omega
    obtain ⟨-, op, rfl, rfl, rfl⟩ := lk
    refine ⟨_, { p with link := .settling _ (across (G := Y.G) S fun j => str (f j)) }, ?_, rfl, rs, sz, fun w =>
      by refine L.next (L.early' (by simp [hl])) _ _ _ _ ?_ ?_ ?_ ?_ ?_; exacts [⟨rfl, rfl, rfl, rfl⟩, L.lines (by simp [hl]), ⟨rfl, op, by rw [rs]⟩, nofun, nofun]⟩
    rw [run_lift, Pool.settle, hl]
    simp only [strs_parse f L.card, bind, Except.bind, (L.at hi).get, c.2, need, if_true]
    rfl

theorem fours_parse (x : List Four) : (Parse.elements (4 * x.length)).all (putFours x) = .ok (x.flatMap List.ofFn) := by
  have : putFours x = putF (x.flatMap List.ofFn) := by simp [putFours, putF, List.flatMap_assoc]
  rw [this]
  exact Honest.all_elements (by simp [List.length_flatMap, Nat.mul_comm])
theorem fours_back (x : List Four) : (List.range x.length).map (fun k => Glaze.four ((x.flatMap List.ofFn).drop (4 * k))) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatMap_cons]
    refine congrArg₂ List.cons (by funext j; fin_cases j <;> simp [Glaze.four]) (Eq.trans (List.map_congr_left fun k _ => ?_) ih)
    simp only [Function.comp]
    rw [show 4 * (k + 1) = (List.ofFn a).length + 4 * k by simp; omega, List.drop_append]
    simp

theorem round_link (m : Bytes) : RoundStep K g dealt i S B (.link m) fun _ p => (p.openLinks m : Except _ _) := by
  refine ⟨fun _ _ => rfl, fun t s id h r mm seed z _ _ rs sz _ => ⟨fun e p L => err_of fun ⟨out, p'⟩ w => ?_, fun y e => ?_⟩⟩
  · obtain ⟨x, links, hl, n, rfl, -⟩ := openLinks_told w
    have n := n.trans (L.sent x hl)
    choose f hf using fun n : ℕ => exists_four links[n]!
    refine carried_none rfl e (.pool4 id f) ⟨⟨rfl, ?_⟩, show List.length _ = _ by rw [putFours_length, n]⟩
    rw [putFours_length, Nat.mul_div_cancel_left _ (by norm_num)]
    exact congrArg _ (List.ext_getElem (by simp) fun n h1 _ => by simp [hf, h1])
  obtain ⟨y, os⟩ := y
  obtain ⟨⟨c, ml⟩, rfl⟩ := carried_some rfl e
  cases y <;> try exact c.elim
  obtain ⟨rfl, em⟩ := c
  rename_i id f
  dsimp only at ml
  subst sz
  rw [ml, Nat.mul_div_cancel_left _ (by norm_num)] at em
  refine ⟨Bool.false_ne_true, rfl, _, rfl, fun z => if_neg (by simp [z]), fun p L => ?_⟩
  have st := L.step
  have lk := L.link
  split
  · rename_i w
    refine err_of fun ⟨out, p'⟩ w' => ?_
    obtain ⟨_, _, hl, -⟩ := openLinks_told w'
    rw [hl] at st
    rw [if_pos st] at w; cases w
  · rename_i w
    split at w <;> cases w
    rename_i c
    cases hl : p.link <;> rw [hl] at st lk <;> dsimp only at st <;> try omega
    rename_i x
    refine ⟨p.checkSecret, { p with link := .opened { x with links := (List.range r.size).map fun n => four (f n) } }, ?_, by rw [← L.own.2.2.2.2]; rfl, rs, rfl,
      fun w => by refine L.next (L.early' (by simp [hl])) _ _ _ _ ?_ ?_ ?_ ?_ ?_; exacts [⟨rfl, rfl, rfl, rfl⟩, L.lines (by simp [hl]), ⟨rfl, lk.2, rfl⟩, nofun, nofun]⟩
    have := fours_parse ((List.range r.size).map fun n => four (f n))
    have b := fours_back ((List.range r.size).map fun n => four (f n))
    rw [List.length_map, List.length_range] at this b
    rw [run_lift, Pool.openLinks, hl]
    simp only [L.sent x hl, em, this]
    exact congrArg (fun l => some (Except.ok (p.checkSecret, { p with link := .opened { x with links := l } }))) b

theorem thirds_get (a b c : Party Y.ρ → Bytes) {l j} (h : At (G := Y.G) S l j) :
    let all := (across (G := Y.G) S fun j => [a j, b j, c j]).flatten
    all[3 * l + 0]! = a j ∧ all[3 * l + 1]! = b j ∧ all[3 * l + 2]! = c j := by
  unfold At at h
  rw [across_eq]
  generalize members (G := Y.G) S = L at h
  induction L generalizing l with
  | nil => cases h
  | cons x L ih =>
    cases l with
    | zero => cases h; simp
    | succ l => simpa [Nat.mul_succ] using ih h
theorem round_echo (hi : i ∈ S) (m : Bytes) : RoundStep K g dealt i S B (.echo m) fun _ p => (p.echo m : Except _ _) := by
  refine ⟨fun _ _ => rfl, fun t s id h r mm seed z _ _ rs sz _ => ⟨fun e p L => err_of fun ⟨out, p'⟩ w => ?_, fun y e => ?_⟩⟩
  · obtain ⟨-, -, ⟨all, ⟨n, wa, rfl⟩, -⟩, _, _, _, rfl⟩ := echo_told w
    dsimp only at n
    rw [L.card] at n
    have wl : ∀ l < 3 * S.card, (all[l]!).length = 64 := fun l hl => by
      rw [getElem!_pos all l (n ▸ hl)]; exact wa _ (List.getElem_mem _)
    obtain ⟨f, hf⟩ := exists_at (G := Y.G) (S := S) (fun l (x : Glaze.Game.Line) => str x.1 = all[3 * l + 0]! ∧ str x.2.1 = all[3 * l + 1]! ∧
        str x.2.2 = all[3 * l + 2]!) fun l hl => by
      obtain ⟨x, hx⟩ := exists_str (wl (3 * l + 0) (by omega))
      obtain ⟨y, hy⟩ := exists_str (wl (3 * l + 1) (by omega))
      obtain ⟨z, hz⟩ := exists_str (wl (3 * l + 2) (by omega))
      exact ⟨(x, y, z), hx, hy, hz⟩
    exact carried_none rfl e (.pool2 id f)
      ⟨⟨rfl, thirds_flatten n _ fun l j x => by rw [← (hf l j x).1, ← (hf l j x).2.1, ← (hf l j x).2.2]⟩, trivial⟩
  obtain ⟨y, os⟩ := y
  obtain ⟨⟨c, -⟩, rfl⟩ := carried_some rfl e
  cases y <;> try exact c.elim
  obtain ⟨rfl, rfl⟩ := c
  rename_i id f
  let all := (across (G := Y.G) S fun j => [str (f j).1, str (f j).2.1, str (f j).2.2]).flatten
  have parse : (Parse.many 64 (3 * S.card)).all (across (G := Y.G) S fun j => str (f j).1 ++ str (f j).2.1 ++ str (f j).2.2).flatten = .ok all := by
    have : (across (G := Y.G) S fun j => str (f j).1 ++ str (f j).2.1 ++ str (f j).2.2).flatten = all.flatten := by
      simp only [all, List.flatten_flatten, across_map]; simp
    rw [this]
    refine Honest.all_many (by simp [all, List.length_flatten, across_map, across_sum, Nat.mul_comm]) fun b hb => ?_
    obtain ⟨l, hl, hb⟩ := List.mem_flatten.1 hb
    obtain ⟨j, -, rfl⟩ := mem_across.1 hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> simp
  have part0 : (List.range S.card).map (fun l => all[3 * l + 0]!) = across S fun j => str (f j).1 := range_across fun l j a => (thirds_get (fun j => str (f j).1) (fun j => str (f j).2.1) (fun j => str (f j).2.2) a).1
  have part1 : (List.range S.card).map (fun l => all[3 * l + 1]!) = across S fun j => str (f j).2.1 := range_across fun l j a => (thirds_get (fun j => str (f j).1) (fun j => str (f j).2.1) (fun j => str (f j).2.2) a).2.1
  have part2 : (List.range S.card).map (fun l => all[3 * l + 2]!) = across S fun j => str (f j).2.2 := range_across fun l j a => (thirds_get (fun j => str (f j).1) (fun j => str (f j).2.1) (fun j => str (f j).2.2) a).2.2
  refine ⟨Bool.false_ne_true, rfl, if r.step = 1 ∧ f i = r.own then some (.secret r.secret, { r with step := 2, lines := f }) else none, ?_,
    fun z => if_neg (by simp [z]), fun p L => ?_⟩
  · rw [Round.next]
    split
    · rw [feed_after _ _ (noDraw_members _ _ _ (by exact fun _ _ => trivial)), ev₂_bind,
        ev₂_members _ _ _ _ _ _ _ (fun _ => ()) _ _ fun j _ => ev₂_accept .., PMF.pure_bind]
      rfl
    · rfl
  have st := L.step
  have text : p.link = .started → p.echo (across (G := Y.G) S fun j => str (f j).1 ++ str (f j).2.1 ++ str (f j).2.2).flatten =
      if f i = r.own then .ok (p.tossSecret, { p with
        roots := across (G := Y.G) S fun j => str (f j).1, tossCommits := across (G := Y.G) S fun j => str (f j).2.1
        checkCommits := across (G := Y.G) S fun j => str (f j).2.2, link := .echoed }) else .error .coordinator := fun hl => by
    rw [Pool.echo, hl]
    simp only [L.card, parse, bind, Except.bind, part0, part1, part2, (L.at hi).get, ← L.own.1, ← L.own.2.1, ← L.own.2.2.1, str_inj, need,
      ← Prod.ext_iff]
    by_cases c : f i = r.own <;> simp only [c, if_true, if_false] <;> rfl
  split
  · rename_i w
    refine err_of fun ⟨out, p'⟩ w' => ?_
    have hl := (echo_told w').1
    rw [hl] at st
    rw [text hl] at w'
    split at w'
    · rw [if_pos ⟨st, ‹_›⟩] at w; cases w
    · cases w'
  · rename_i w
    split at w <;> cases w
    rename_i c
    cases hl : p.link <;> rw [hl] at st <;> dsimp only at st <;> try omega
    exact ⟨p.tossSecret, _, by rw [run_lift, text hl, if_pos c.2], by rw [← L.own.2.2.2.1]; rfl, rs, sz,
      fun w => by refine L.next (L.early' (by simp [hl])) _ _ _ _ ?_ ?_ ?_ ?_ ?_; exacts [⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, nofun, nofun]⟩

end Refine.Glaze.Play
