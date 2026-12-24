import Refine.Glaze.Proof.Reasons.Pool
import Refine.Glaze.Proof.Carried.Early
/-! # Reasons in Commit and Reveal -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup} {g : Y.Tables} {S : Finset (Party Y.ρ)}

theorem head_parse (m : Bytes) : (Parse.all (do pure (← Parse.take 32, ← Parse.num 2)) m = .ok (m.take 32, blockIn m) ∧ m.length = 34) ∨
    (Parse.all (do pure (← Parse.take 32, ← Parse.num 2)) m = .error .malformed ∧ m.length ≠ 34) := by
  rcases e : Parse.all (do pure (← Parse.take 32, ← Parse.num 2)) m with a | ⟨id, b⟩
  · refine .inr ⟨by rw [all_err e], fun l => ?_⟩
    have : Parse.all (do pure (← Parse.take 32, ← Parse.num 2)) m = .ok (m.take 32, blockIn m) :=
      Parse.all_ok.2 (Parse.bind_some.2 ⟨_, _, Parse.take_some.2 ⟨by omega, rfl, rfl⟩, Parse.bind_some.2 ⟨_, _,
        Parse.num_some.2 ⟨by simp; omega, rfl, rfl⟩, Parse.pure_some.2 ⟨rfl, by simp; omega⟩⟩⟩)
    rw [this] at e; cases e
  · obtain ⟨_, _, h1, h⟩ := Parse.bind_some.1 (Parse.all_ok.1 e)
    obtain ⟨_, _, h2, h⟩ := Parse.bind_some.1 h
    obtain ⟨l1, rfl, rfl⟩ := Parse.take_some.1 h1
    obtain ⟨l2, rfl, rfl⟩ := Parse.num_some.1 h2
    obtain ⟨x, y⟩ := Parse.pure_some.1 h
    cases x
    refine .inl ⟨rfl, ?_⟩
    have := congrArg List.length y
    simp at this l2; omega

theorem sees_commit : Sees (· matches .commit _) := by
  intro Y K g pub dealt s t c hg _ sim i S x hx hi p hp a h seed f y σ' e
  cases x <;> first | cases hx | skip
  rename_i m
  rcases kept_step hp e with ⟨e, rfl, w, z⟩ | ⟨o, q, rfl, w, z⟩ <;> rw [z]
  · refine ⟨fun e' v => ?_, _, rfl, .some h⟩
    cases v
    unfold Pool.commit at w
    rcases head_parse m with ⟨u, l⟩ | ⟨u, l⟩ <;> rw [u] at w
    swap
    · cases w; exact if_neg l
    refine (if_pos l).trans ?_
    rcases lift_err w with w | ⟨_, w, w₁⟩
    · cases w
    cases w
    rcases lift_err w₁ with w | ⟨_, -, w⟩
    · unfold Pool.names need at w; split at w <;> cases w; rfl
    dsimp only at w
    split at w
    swap; · cases w; rfl
    rcases lift_err w with w | ⟨_, -, w⟩
    · unfold orElse at w; cases hq : p.toss <;> rw [hq] at w <;> cases w; rfl
    · obtain ⟨_, w⟩ := opt_err w; cases w
  · obtain ⟨-, -, _, -, drawn, _, cm, -, l, rfl, rfl⟩ := History.commit_inv w
    exact ⟨nofun, _, rfl, .some (h.put _ (by show List.take 64 _ = _; rw [← l, List.take_left]))⟩

theorem sees_reveal : Sees (· matches .reveal ..) := by
  intro Y K g pub dealt s t c hg _ sim i S x hx hi p hp a h seed f y σ' e
  have R := K.reads g 0 hg
  obtain ⟨id, hd, r, mm, sz, rs, sm, L⟩ := sim.live hi hp
  have aid : cut 32 a.id = id := by rw [h.named.1, L.named.1, cut_str]
  have aset := h.named.2.1.trans L.named.2.1
  cases x <;> first | cases hx | skip
  rename_i m M
  have shape {x} (e : Parse.all (do pure (← Parse.take 32, ← Parse.num 2, ← Parse.string, ← Parse.many 64 p.set.length,
      ← Parse.take (Y.ρ.K * 1920))) m = .ok x) : 38 ≤ m.length ∧ x.1 = m.take 32 ∧ x.2.1 = blockIn m ∧ x.2.2.1.length = number ((m.drop 34).take 4) ∧
      x.2.2.2.1.length = p.set.length ∧ (∀ b ∈ x.2.2.2.1, b.length = 64) ∧ x.2.2.2.2.length = Y.ρ.K * 1920 ∧
      m.drop 38 = x.2.2.1 ++ (x.2.2.2.1.flatten ++ x.2.2.2.2) := by
    obtain ⟨_, _, h1, k1⟩ := Parse.bind_some.1 (Parse.all_ok.1 e)
    obtain ⟨_, _, h2, k2⟩ := Parse.bind_some.1 k1
    obtain ⟨_, _, h3, k3⟩ := Parse.bind_some.1 k2
    obtain ⟨_, _, h4, k4⟩ := Parse.bind_some.1 k3
    obtain ⟨_, _, h5, k5⟩ := Parse.bind_some.1 k4
    clear e k1 k2 k3 k4
    obtain ⟨_, _, h6, h7⟩ := Parse.bind_some.1 h3
    obtain ⟨l1, rfl, rfl⟩ := Parse.take_some.1 h1
    obtain ⟨l2, rfl, rfl⟩ := Parse.num_some.1 h2
    obtain ⟨l6, rfl, rfl⟩ := Parse.num_some.1 h6
    obtain ⟨rfl, rfl⟩ := Parse.pure_some.1 k5
    have e5 := Parse.take_eq h5
    have e4 := Parse.many_eq h4
    have e7 := Parse.take_eq h7
    simp only [List.drop_drop, List.length_drop] at l2 l6 e7 h7 ⊢
    refine ⟨by omega, trivial, rfl, (Parse.take_le h7).1, (Parse.many_shape h4).1, (Parse.many_shape h4).2.1, (Parse.take_le h5).1, ?_⟩
    rw [e7, e4, e5, List.append_nil]
  have sz' : (Y.numbers (K.X g 0) (dealt i).1).perBlock * ((Y.numbers (K.X g 0) (dealt i).1).cells * (Y.numbers (K.X g 0) (dealt i).1).bits / 8) =
      Y.ρ.K * 1920 := by simp [Setup.numbers, Setting.cells]
  rcases kept_step hp e with ⟨er, rfl, w, z⟩ | ⟨o, q, rfl, w, z⟩ <;> rw [z] <;> rw [run_lift, Option.some.injEq, Pool.reveal, sz'] at w
  · refine ⟨fun e' v => ?_, _, rfl, .some h⟩
    cases v
    show (if _ then _ else _) = _
    rw [h.named.2.1]
    rcases u : Parse.all (do pure (← Parse.take 32, ← Parse.num 2, ← Parse.string, ← Parse.many 64 p.set.length,
      ← Parse.take (Y.ρ.K * 1920))) m with e' | x
    · rw [u] at w
      cases w
      rw [all_err u, if_neg]
      rintro ⟨l1, l2⟩
      have tk {n : ℕ} {s : Bytes} (h : n ≤ s.length) : Parse.take n s = some (s.take n, s.drop n) := Parse.take_some.2 ⟨h, rfl, rfl⟩
      have nu {n : ℕ} {s : Bytes} (h : n ≤ s.length) : Parse.num n s = some (number (s.take n), s.drop n) := Parse.num_some.2 ⟨h, rfl, rfl⟩
      have d34 : (m.drop 32).drop 2 = m.drop 34 := List.drop_drop
      have str' : Parse.string ((m.drop 32).drop 2) = some (((m.drop 34).drop 4).take (number ((m.drop 34).take 4)),
          ((m.drop 34).drop 4).drop (number ((m.drop 34).take 4))) := by
        rw [d34]; exact Parse.bind_some.2 ⟨_, _, nu (n := 4) (by simp; omega), tk (by simp; omega)⟩
      have mn {n : ℕ} {s : Bytes} (h : n * 64 ≤ s.length) : ∃ x, Parse.many 64 n s = some (x, s.drop (n * 64)) := ⟨_, Parse.map_some.2 ⟨_, tk h, rfl⟩⟩
      have eb {α β : Type} {q : Parse α} {k : α → Parse β} {s a t} (h : q s = some (a, t)) (e : ∃ x, k a t = some (x, [])) :
          ∃ x, (q >>= k) s = some (x, []) := ⟨_, Parse.bind_some.2 ⟨_, _, h, e.choose_spec⟩⟩
      obtain ⟨cms, hc⟩ := mn (n := p.set.length) (s := ((m.drop 34).drop 4).drop (number ((m.drop 34).take 4))) (by simp; omega)
      obtain ⟨x, hx⟩ : ∃ x, (do pure (← Parse.take 32, ← Parse.num 2, ← Parse.string, ← Parse.many 64 p.set.length,
          ← Parse.take (Y.ρ.K * 1920)) : Parse _) m = some (x, []) :=
        eb (tk (by omega)) (eb (nu (by simp; omega)) (eb str' (eb hc (eb (tk (by simp; omega)) ⟨_, Parse.pure_some.2 ⟨rfl, by simp; omega⟩⟩))))
      rw [Parse.all_ok.2 hx] at u; cases u
    · obtain ⟨l1, -, -, l2, l3, l4, l5, l6⟩ := shape u
      have := congrArg List.length l6
      rw [List.length_drop, List.length_append, List.length_append, Honest.flatten_length _ l4, l2, l3, l5] at this
      rw [if_pos ⟨l1, by omega⟩]
      rw [u] at w
      have step {α β : Type} {x : Except Abort α} {k : α → Except Abort β} {e} (h : (x >>= k) = .error e) : x = .error e ∨ ∃ v, k v = .error e := by
        cases x with
        | error _ => exact .inl (by cases h; rfl)
        | ok v => exact .inr ⟨v, h⟩
      have nd {P : Prop} {e} (h : need P .coordinator = .error e) : Abort.coordinator = e := by unfold need at h; split at h <;> cases h; rfl
      obtain ⟨_, _, _, _, _⟩ := x
      rcases step (x := p.names _ _) w with w | ⟨_, w⟩; · exact nd w
      rcases step w with w | ⟨_, w⟩; · exact nd w
      rcases step w with w | ⟨_, w⟩
      · unfold orElse at w; cases hq : p.toss <;> rw [hq] at w <;> cases w; rfl
      split at w
      · rcases step w with w | ⟨_, w⟩
        exacts [nd w, nomatch w]
      · cases w; rfl
  simp only [ex_bind, need_ok, orElse_ok] at w
  obtain ⟨⟨id', b, M', cms, sums⟩, pu, _, nm, _, rfl, tt, ht, w⟩ := w
  obtain ⟨l1, rfl, rfl, -, l3, l4, l5, l6⟩ := shape pu
  clear pu
  dsimp only at l3 l4 l5 l6 w nm
  split at w
  swap; · cases w
  simp only [ex_bind, need_ok, ex_pure, Prod.mk.injEq] at w
  obtain ⟨_, -, -, rfl⟩ := w
  obtain ⟨u, rfl⟩ := exists_strs (G := Y.G) (S := S) (l3.trans L.card) l4
  obtain ⟨v, rfl⟩ := @exists_padded Y.G (kitOf Y) _ l5
  have rest : m.drop (38 + M'.length) = (across (G := Y.G) S fun j => str (u j)).flatten ++ padded v := by rw [← List.drop_drop, l6, List.drop_left]
  have sums : (m.drop (38 + M'.length)).drop (64 * a.set.length) = padded v := by
    rw [rest, h.named.2.1, ← l3, Nat.mul_comm, ← Honest.flatten_length _ l4, List.drop_left]
  have cm (j) (hj : j ∈ S) : cut 64 ((m.drop (38 + M'.length)).drop (64 * a.set.idxOf j.val)) = u j := by rw [rest, aset, drop_strs u hj]
  have ts := h.toss
  have tg := L.tag.1
  rw [ht] at ts tg
  obtain ⟨tag, -, tg⟩ := Option.map_eq_some_iff.1 tg
  have sd : cut 64 (a.toss.elim [] (·.seed)) = tag := by
    cases ea : a.toss <;> rw [ea] at ts <;> cases ts
    rename_i w; rw [Option.elim_some, w.1]; exact (congrArg _ tg.symm).trans (cut_str _)
  obtain ⟨v', e1, e2⟩ : ∃ v', (anyOf (padded (G := Y.G) · = padded v)).getD 0 = v' ∧ padded v' = padded v := by
    rcases e : anyOf (padded (G := Y.G) · = padded v) with _ | v'
    exacts [(anyOf_none e v rfl).elim, ⟨v', rfl, anyOf_some (P := (padded (G := Y.G) · = padded v)) e⟩]
  have mu : Common.take 64 (g (.inl (.inl (trAt g pub.1 ++ ([0, 0] ++ M'))))) =
      read ((K.X g 0).shake ((Y.numbers (K.X g 0) (dealt i).1).tr ++ [0, 0] ++ M')) 0 64 := by
    have : str (g (.inl (.inl (trAt g pub.1 ++ ([0, 0] ++ M'))))) = read _ 0 256 := R.gives (.inl (.inl _))
    show (str _).take 64 = _
    rw [this, read_take _ 64 256 (by omega), trAt_eq R, (sim.keys i).1, List.append_assoc]
  have bl : blockIn m < 2 ^ 16 := by have := Parse.num_lt (Parse.num_some.2 ⟨by simp; omega, rfl, rfl⟩ : Parse.num 2 (m.drop 32) = _); unfold blockIn; omega
  refine ⟨nofun, _, (Yields.bind (p := Common.digest hashed _ _) (a := Common.take 64 (g (.inl (.inl (trAt g pub.1 ++ ([0, 0] ++ M'))))))
    ((Yields.look _).bind ((Yields.look _).bind rfl))
    ((Yields.look _).bind rfl)), .some (h.put _ ?_)⟩
  rw [SameBlock, SameBound]
  dsimp only
  refine ⟨?_, by rw [mu]; rfl, sums, across_congr fun j hj => by rw [cm j hj], rfl, rfl⟩
  rw [aid, sd, sums, e1, show onSet (Γ := Y.G) S (fun j => cut 64 ((m.drop (38 + M'.length)).drop (64 * a.set.idxOf j.val))) = onSet S u from
    funext fun j => by unfold onSet; split <;> [exact congrArg some (cm j ‹_›); rfl], mu]
  refine Eq.trans (R.gives (.inl (.inr (.inl (.inl (.content ..))))) bl (by rw [given_onSet, across_length, hi.2.2.1]) (by simp [Mldsa.read])) ?_
  have nm : m.take 32 = p.id := (need_ok.1 nm).1
  rw [prog_digest _ _ _ _ _ (by decide), given_onSet, across_map, across_map, e2, nm, L.named.1, tg, L.named.2.1, across_map]
  rfl

theorem sees_pool : Sees (· matches .retire _ | .echo _ | .toss _ | .link _ | .check _ | .settle _ | .ready _ | .commit _ | .reveal ..) := by
  intro Y K g pub dealt s t c hg k sim i S x hx
  cases x <;> first | cases hx | skip
  all_goals first | exact sees_rounds Y K g pub dealt s t c hg k sim i S _ rfl | exact sees_commit Y K g pub dealt s t c hg k sim i S _ rfl
                  | exact sees_reveal Y K g pub dealt s t c hg k sim i S _ rfl

end Refine.Glaze.Play
