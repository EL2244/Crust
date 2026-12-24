import Refine.MoulinUnaided.Statement.Played
import Refine.MoulinUnaided.Proof.Plays
/-! # The sessions send what the scheme's party sends -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Common _root_.Moulin _root_.MoulinUnaided Classical

theorem weighted : Weighted := by
  intro K _ ps S r n hS j hj
  have nd := S.sort_nodup (· ≤ ·)
  have mem : j ∈ S.sort (· ≤ ·) := by simpa using hj
  have lt := List.idxOf_lt_length_of_mem mem
  have at' k (h : k < (S.sort (· ≤ ·)).length) : ((S.sort (· ≤ ·)).map (rank ps)).getD k 0 = rank ps (S.sort (· ≤ ·))[k] := by
    rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]
  unfold Parties.weight lagrange Parties.others Parties.places
  simp only [List.length_map]
  rw [at' _ lt, List.getElem_idxOf, List.nodup_range.erase_eq_filter, ← List.prod_toFinset _ (List.nodup_range.filter _)]
  refine Finset.prod_bij (fun k _ => (S.sort (· ≤ ·)).getD k 0) (fun k hk => ?_) (fun a ha b hb e => ?_) (fun i hi => ?_) fun k hk => ?_
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, bne_iff_ne] at hk
    rw [List.getD_eq_getElem _ _ hk.1, Finset.mem_erase]
    exact ⟨fun e => hk.2 (by rw [← e, nd.idxOf_getElem]), (Finset.mem_sort _).1 (List.getElem_mem _)⟩
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at ha hb
    rwa [List.getD_eq_getElem _ _ ha.1, List.getD_eq_getElem _ _ hb.1, nd.getElem_inj_iff] at e
  · have hi := Finset.mem_erase.1 hi
    have mi : i ∈ S.sort (· ≤ ·) := by simpa using hi.2
    have li := List.idxOf_lt_length_of_mem mi
    refine ⟨_, ?_, by rw [List.getD_eq_getElem _ _ li, List.getElem_idxOf]⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, bne_iff_ne]
    exact ⟨li, fun e => hi.1 ((List.idxOf_inj mi).1 e)⟩
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hk
    rw [at' _ hk.1, List.getD_eq_getElem _ _ hk.1]
theorem playsBatch : PlaysBatch := by
  intro ε ω O ch s g i n m sid t old h p e1 e2 e3 e4 e5
  refine ⟨fun x e => ⟨_, _, rfl, ?_⟩, fun l live dw => ⟨_, _, rfl, ?_⟩⟩
  · simp only [Batching.load, p, if_true, e, e1, e2, e3, e4, e5]; rfl
  · simp only [Batching.checkKey, commits, p, if_true]
    cases Checking.start O ch "load-commit" "load-open" _ <;> rfl
theorem play_given (g) (m : Machine) (p k) :
    play g True (m.given (act (.passes p)) k) = (play g True k).map fun r => (r.1, .passes p :: r.2) := by
  show (play g True (@ite _ True (Classical.propDecidable _) k m.quiet)).map _ = _
  rw [if_pos trivial]
theorem play_send {α} (g ok p v) (k : _ → _root_.MoulinUnaided.Party α) :
    play g ok (act (.send p v) >>= k) = (play g ok (k ())).map fun r => (r.1, .send p v :: r.2) := rfl
theorem play_pure {α} (g ok) (a : α) : play g ok (pure a) = some (a, []) := rfl
theorem conv_first (x : KeyingShare) (b w h h') : x.first b w h .conv = x.first b w h' .conv := by
  cases b <;> simp only [KeyingShare.first, Field.of, Pi.add_apply, Pi.single_eq_same, Bool.false_eq_true, if_false, if_true,
    Pi.single_eq_of_ne (show _root_.MoulinUnaided.Field.conv ≠ .load from nofun)]
def isGen : Task → Bool | .keygen _ => true | _ => false
theorem run_go (g i n) (m : Machine) (sid t sd D a db) : ∃ p p', acts g (m.keying i n sid t [.go, .committed, .seed sd, .sums D a db]) =
    [.passes p, .send p' ((m.got sid false).keying.opened (isGen t) (g (.weights (label sid) sd)) (g (.expandA sd.rho)) + if t.first i then
      _root_.MoulinUnaided.Field.opened.of (fun ι => group (shift (g (.weights (label sid) sd)) (if isGen t then 0 else D) db) ι, 0) else 0)] := by
  cases t <;> exact ⟨_, _, (congrArg (fun r => (Option.map Prod.snd r).getD []) (play_given g m _ _)).trans rfl⟩
theorem run_steps (g i n) (m : Machine) (sid t sd D a db Xi b y) : let x := (m.got sid false).keying; let run L := acts g (m.keying i n sid t L)
    (∃ p, run [] = [.send p (x.first (isGen t) (m.got sid false).wide (t.weight Fp i • m.sh (t.old.getD 0)))]) ∧
    (∃ p, run [.seed sd, .sums D a db] = [.commit p (x.seedCheck (isGen t) sd D)]) ∧
    ∃ p, run [.opened Xi b y, .go, .committed, .seed sd, .sums D a db] = [.commit p (x.openedCheck (isGen t) (g (.weights (label sid) sd))
      (g (.expandA sd.rho)) (Xi - shift (g (.weights (label sid) sd)) (if isGen t then 0 else D) db) b y)] := by
  cases t <;> exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, _, rfl⟩
theorem playsKeying : PlaysKeying := by
  intro ε ω O expand K E R ch s g i n m sid t Δ me x run next p gen first wide gw ga
  replace gen : s.old.isNone = isGen t := by cases t <;> exact gen
  unfold Making.gen
  have z (u : Sums) (hu : s.old.isNone → u.D = 0) : (if isGen t then 0 else u.D) = u.D := by
    split_ifs with c; exacts [(hu (gen.trans c)).symm, rfl]
  refine ⟨fun e => ?_, fun u l hu => ⟨⟨_, _, rfl, rfl⟩, ?_, fun sd => ⟨fun k l₀ e => ?_, ?_, fun y₀ k l₀ c e => ?_, ?_⟩⟩⟩
  · obtain ⟨⟨q, h⟩, -⟩ := run_steps g i n m sid t 0 0 0 0 0 0 0
    refine ⟨q, _, h, ?_⟩
    simp only [Making.convert, Making.gen, withFirst, p, gen, wide, x, me, if_true, List.length_singleton, Nat.sub_self,
      List.replicate_zero, List.append_nil] at e ⊢
    cases c : isGen t
    · rw [e (by simp [c])]
    · simp only [if_true]; rw [conv_first]
  · obtain ⟨-, ⟨q, h⟩, -⟩ := run_steps g i n m sid t (chunk 12 (l.values P 0) 0) u.D u.a u.db 0 0 0
    refine ⟨q, _, h, ?_⟩
    simp only [Making.step, Making.mine, Making.gen, commits, Chan.bind, p, if_true, gen]
    cases Checking.start O _ "seed-commit" "seed-open" _ <;> rfl
  · obtain ⟨q, q', h⟩ := run_go g i n m sid t sd u.D u.a u.db
    rw [z u hu, gw, ga, first] at h
    simp only [next, Making.next, e, Making.gen, gen, p, true_and]
    have listed (c : isGen t = true) : (play g True (m.keying i n sid t [.go, .committed, .seed sd, .sums u.D u.a u.db])).map (·.1.1.1) =
        some (some (sid, sd, listing (weightsOf O ch.sid sd) me.dealt.2)) := by
      cases t <;> first | cases c | skip
      rw [← gw]; exact (congrArg (Option.map (·.1.1.1)) (play_given g m _ _)).trans rfl
    generalize isGen t = b at h listed
    cases b <;> refine ⟨q, q', _, _, h, rfl, ?_, fun c e => by first | cases c; done | exact ⟨_, rfl, e ▸ listed rfl⟩⟩ <;> by_cases c : ch.place = 0 <;>
      simp only [c, decide_true, decide_false, if_true, if_false, Bool.false_eq_true, Field.of, Pi.add_apply, Pi.single_eq_same,
        Pi.zero_apply, Prod.fst_add, Prod.snd_add, add_zero, List.nil_append, List.append_nil, Prod.fst_zero, Prod.snd_zero] <;> rfl
  · obtain ⟨-, -, q, h⟩ := run_steps g i n m sid t sd u.D u.a u.db (s.opened l).2.1 (s.opened l).1 (s.opened l).2.2
    refine ⟨q, _, h, ?_⟩
    simp only [next, Making.next, Making.mine, Making.gen, Making.opened, commits, p, if_true, gen, z u hu, gw, ga, x, me]
    cases Checking.start O _ _ _ _ <;> rfl
  · obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 (Option.isNone_iff_eq_none.not.1 c)
    simp only [Making.close, e, Making.gen, ho, Option.isNone_some, Bool.false_eq_true, if_false, check, Option.map_some, due]
    by_cases d : Conforms s.new.model (weightsOf O ch.sid sd) (s.opened y₀).2.1 (dqOf u.D u.a) (listsOf (l.listed q 1)) <;>
      simp only [d, if_true, if_false, iff_true, iff_false] <;> first | rfl | exact Bool.false_ne_true
  · rintro c y₀ k l₀ rfl rfl e
    refine (congrArg _ ((play_given ..).trans (congrArg _ (play_ora _)))).trans ?_
    rw [gw]
    simp only [Making.close, e, Making.gen, gen, isGen, if_true, hu gen, check]
    by_cases a : Accepted (s.opened y₀).1 (s.opened y₀).2.2 <;>
      by_cases d : Conforms s.new.model (weightsOf O ch.sid sd) (s.opened y₀).2.1 (dqOf 0 u.a) (listsOf (y₀.listed q 1)) <;>
      simp only [a, d, and_self, true_and, false_and, if_true, if_false, Machine.quiet, play_pure, Option.map_some] <;> rfl
theorem playsJoin : PlaysJoin := by
  intro ε ω O K E ch s g n m sid t h u sd Xi b t' x y l e w
  refine ⟨fun a b => by rw [a, b]; rfl, fun f hf => ⟨listing w f.dealt.2, _, ?_, by rw [← hf]; rfl⟩, ?_⟩
  · show Option.map _ (fetching g f (@ite _ True (Classical.propDecidable _) _ _)) = _
    rw [if_pos trivial]
    show some (some (sid, sd, listing w (Function.update m.got sid (Function.update (m.got sid) true f) sid true).dealt.2)) = _
    rw [Function.update_self, Function.update_self]
  refine (congrArg _ ((play_given ..).trans (congrArg _ (play_ora _)))).trans ?_
  simp only [joining, check, e]
  by_cases d : Conforms s.new.model w Xi (dqOf u.D u.a) (listsOf (l.listed q 1)) <;>
    simp only [w] at d <;> simp only [w, d, if_true, if_false, Machine.quiet, play_pure, Option.map_some] <;> rfl
theorem played : Played := ⟨weighted, playsBatch, playsKeying, playsJoin⟩
end Refine.MoulinUnaided.Wire
