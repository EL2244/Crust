import Refine.MoulinBlock.Statement.PlayedKeys
import Refine.MoulinBlock.Proof.Played
import Refine.MoulinBlock.Proof.Attempts
/-! # Key sessions and the coordinator's last step send what the scheme with blocks sends -/
noncomputable section
namespace Refine.MoulinBlock
open Common _root_.Moulin Classical
open _root_.MoulinUnaided (Attempt assemble Accepted group listing shift dqOf Conforms Field.of)
open Refine.MoulinUnaided (Gives)
open Refine.MoulinUnaided.Wire hiding M Both play acts fetching play_ora both_digest both_openV play_given play_send play_pure isGen
  run_go run_steps playsKeying playsJoin PlaysKeying PlaysJoin Sums
open _root_.Block (Machine Task ora act label)
variable [set : Grade]

theorem play_send {α} (g ok p v) (k : _ → Block.Party α) :
    play g ok (act (.send p v) >>= k) = (play g ok (k ())).map fun r => (r.1, .send p v :: r.2) := rfl
theorem play_pure {α} (g ok) (a : α) : play g ok (pure a) = some (a, []) := rfl
def isGen : Task → Bool | .keygen _ => true | _ => false
theorem run_go (g i n) (m : Machine) (sid t sd D a db) : ∃ p p', acts g (m.keying i n sid t [.go, .committed, .seed sd, .sums D a db]) =
    [.passes p, .send p' (renamed (_root_.MoulinUnaided.KeyingShare.opened (m.got sid false).keying (isGen t) (g (.weights (label sid) sd))
      (g (.expandA sd.rho)) + if t.first i then _root_.MoulinUnaided.Field.opened.of
        (fun ι => group (shift (g (.weights (label sid) sd)) (if isGen t then 0 else D) db) ι, 0) else 0))] := by
  rw [renamed_add, apply_ite renamed, renamed_opened, renamed_zero, _root_.MoulinUnaided.KeyingShare.opened, renamed_opened]
  cases t <;> exact ⟨_, _, (congrArg (fun r => (Option.map Prod.snd r).getD []) (play_given g m _ _)).trans rfl⟩
theorem run_steps (g i n) (m : Machine) (sid t sd D a db Xi b y) : let x : _root_.MoulinUnaided.KeyingShare := (m.got sid false).keying
    let run L := acts g (m.keying i n sid t L)
    (∃ p, run [] = [.send p (renamed (x.first (isGen t) (m.got sid false).wide (t.weight Fp i • m.sh (t.old.getD 0))))]) ∧
    (∃ p, run [.seed sd, .sums D a db] = [.commit p (x.seedCheck (isGen t) sd D)]) ∧
    ∃ p, run [.opened Xi b y, .go, .committed, .seed sd, .sums D a db] = [.commit p (x.openedCheck (isGen t) (g (.weights (label sid) sd))
      (g (.expandA sd.rho)) (Xi - shift (g (.weights (label sid) sd)) (if isGen t then 0 else D) db) b y)] := by
  simp only [renamed_first]
  cases t <;> exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, _, rfl⟩
theorem playsKeying : PlaysKeying := by
  intro ε ω O expand K E R ch s g i n m sid t Δ me x run next p gen first wide gw ga
  replace gen : s.old.isNone = isGen t := by cases t <;> exact gen
  unfold Making.gen
  have z (u : MoulinUnaided.Wire.Sums) (hu : s.old.isNone → u.D = 0) : (if isGen t then 0 else u.D) = u.D := by
    split_ifs with c; exacts [(hu (gen.trans c)).symm, rfl]
  refine ⟨fun e => ?_, fun u l hu => ⟨⟨_, _, rfl, rfl⟩, ?_, fun sd => ⟨fun k l₀ e => ?_, ?_, fun y₀ k l₀ c e => ?_, ?_⟩⟩⟩
  · obtain ⟨⟨q, h⟩, -⟩ := run_steps g i n m sid t 0 0 0 0 0 0 0
    refine ⟨q, _, h, ?_⟩
    simp only [Making.convert, Making.gen, withFirst, p, gen, wide, x, me, if_true, List.length_singleton, Nat.sub_self,
      List.replicate_zero, List.append_nil, renamed] at e ⊢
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
      cases t <;> cases c
      rw [← gw]; exact (congrArg (Option.map (·.1.1.1)) (play_given g m _ _)).trans rfl
    generalize isGen t = b at h listed
    cases b <;> refine ⟨q, q', _, _, h, rfl, ?_, fun c e => by first | cases c; done | exact ⟨_, rfl, e ▸ listed rfl⟩⟩ <;> by_cases c : ch.place = 0 <;>
      simp only [c, decide_true, decide_false, if_true, if_false, Bool.false_eq_true, renamed, Field.of, Pi.add_apply, Pi.single_eq_same,
        Pi.zero_apply, Prod.fst_add, Prod.snd_add, add_zero, List.nil_append, List.append_nil] <;> rfl
  · obtain ⟨-, -, q, h⟩ := run_steps g i n m sid t sd u.D u.a u.db (s.opened l).2.1 (s.opened l).1 (s.opened l).2.2
    refine ⟨q, _, h, ?_⟩
    simp only [next, Making.next, Making.mine, Making.gen, Making.opened, commits, p, if_true, gen, z u hu, gw, ga, x, me]
    cases Checking.start O _ _ _ _ <;> rfl
  · obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 (Option.isNone_iff_eq_none.not.1 c)
    rw [show @Block.dqOf = dqOf from rfl]
    simp only [Making.close, e, Making.gen, ho, Option.isNone_some, Bool.false_eq_true, if_false, check]
    by_cases d : Conforms s.new.model (weightsOf O ch.sid sd) (s.opened y₀).2.1 (dqOf u.D u.a) (listsOf (l.listed q 1)) <;>
      simp only [d, if_true, if_false, iff_true, iff_false] <;> first | rfl | exact Bool.false_ne_true
  · rintro c y₀ k l₀ rfl ec e
    refine (congrArg _ ((play_given ..).trans (congrArg _ (play_ora _)))).trans ?_
    rw [gw, show Block.Conforms c = Conforms s.new.model from ec ▸ rfl, show @Block.dqOf = dqOf from rfl]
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
  rw [show Block.Conforms h.com = Conforms s.new.model from e ▸ rfl, show @Block.dqOf = dqOf from rfl]
  simp only [joining, check]
  by_cases d : Conforms s.new.model w Xi (dqOf u.D u.a) (listsOf (l.listed q 1)) <;>
    simp only [w] at d <;> simp only [w, d, if_true, if_false, Machine.quiet, play_pure, Option.map_some] <;> rfl
theorem holds_store {m : Machine} {n sid h new D dq} {z : Share} (e : z.sh = (m.got sid new).dealt.1 + D)
    (e' : z.sq = (m.got sid new).dealt.2.1 + modq dq) : HasShare (m.store n sid ⟨h, new, D, dq⟩) sid h z := by
  have s : (m.store n sid ⟨h, new, D, dq⟩).stored sid = some ⟨h, new, D, dq⟩ := Function.update_self ..
  exact ⟨by rw [Machine.sh, s, e]; rfl, by rw [Machine.sq, s, e']; rfl, _, s, rfl⟩
theorem stores : Stores := by
  intro ε ω O g n m sid u sd ch l z gw
  refine ⟨fun expand s i c Δ y₀ k l₀ r G gen hu ec hd e hp => ?_, fun K E s t h Xi b t' x y r ch' l' r' ec hd e e' hp => ?_⟩
  · refine (congrArg (fun o => ∃ x ∈ o, HasShare (Prod.fst x).2 sid _ z) ((play_given ..).trans (congrArg _ (play_ora _)))).mpr ?_
    rw [gw, show Block.Conforms c = Conforms s.new.model from ec ▸ rfl, show @Block.dqOf = dqOf from rfl, hu]
    simp only [Making.close, gen, if_true, hu, check] at e
    cases hs : k.settle O ch.sid l₀ l <;> rw [hs] at e
    · cases e
    by_cases a : Accepted (s.opened y₀).1 (s.opened y₀).2.2 <;>
      by_cases d : Conforms s.new.model (weightsOf O ch.sid sd) (s.opened y₀).2.1 (dqOf 0 u.a) (listsOf (y₀.listed q 1)) <;>
      simp only [a, d, if_true, if_false] at e <;> cases e
    obtain ⟨rfl, hz⟩ := KeyPhase.stored.inj hp
    split_ifs at hz
    cases hz
    rw [if_pos ⟨a, d⟩]
    exact ⟨_, rfl, holds_store (by rw [hd, add_zero]) (by rw [hd])⟩
  · refine (congrArg (fun o => ∃ x ∈ o, HasShare (Prod.fst x).2 sid _ z) ((play_given ..).trans (congrArg _ (play_ora _)))).mpr ?_
    rw [gw, show Block.Conforms h.com = Conforms s.new.model from ec ▸ rfl, show @Block.dqOf = dqOf from rfl]
    simp only [joining, check] at e
    split_ifs at e with d <;> cases e
    simp only [joining, check] at e'
    split_ifs at e' <;> cases e'
    cases hp
    rw [if_pos d]
    exact ⟨_, rfl, holds_store (by rw [hd]) (by rw [hd])⟩

variable {g : (z : IdealSigner.Oracle) → z.Answer}
theorem both_pick (A mu w) : ∃ x, Both g (pick (fun y => ora (.hash y)) A mu w) (pick call A mu w) x :=
  ⟨_, (Both.each 16 fun _ => (Both.hash _).map _).bind ((Both.each 16 fun _ => (Both.hash _).map _).bind (.pure _))⟩
theorem both_accepts (pk msg s) : ∃ x, Both g (accepts (fun y => ora (.hash y)) 55 pk msg s) (accepts call 55 pk msg s) x :=
  ⟨_, Both.bind (Both.bind (Both.bind ((Both.hash _).bind ((Both.hash _).bind (.pure _))) ((Both.hash _).bind (.pure _)))
    ((Both.hash _).bind (.pure _))) (.pure _)⟩
theorem Both.then {α β : Type} {p p'} {a : α} (h : Both g p p' a) (F : α → β) :
    Both g (p >>= fun y => Pure.pure (F y)) (p' >>= fun y => Pure.pure (F y)) (F a) := h.bind (.pure _)
/-- The share of v goes with the pick, which reads the key, the message and public values alone. -/
theorem shareV_eq (f : Fixed) (msg t W') {mu x} (hm : Both g (digest (fun y => ora (.hash y)) f.pk msg) (digest call f.pk msg) mu)
    (hx : Both g (pick (fun y => ora (.hash y)) f.pk.A mu (Moulin.unpack W' + t.a.pub)) (pick call f.pk.A mu (Moulin.unpack W' + t.a.pub)) x) :
    ∃ v : Moulin.Pick → Fp, shareV (fun y => g (.hash y)) f msg t W' = x.map fun p => (p, v p) := by
  unfold shareV Fixed.mu Attempt.openV
  rw [value_eq hm.2]
  exact ⟨_, value_eq (hx.then _).2⟩
theorem both_assemble (pk msg p W' pub ypub Z) : ∃ s, Both g (assemble (fun y => ora (.hash y)) pk msg p W' pub ypub Z)
    (assemble call pk msg p W' pub ypub Z) s ∧ ∀ x ∈ s, Gives (fun y => g (.hash y)) (accepts call 55 pk msg x) True := by
  unfold assemble
  dsimp only
  generalize (⟨p.ct, _, _⟩ : Sig) = s
  obtain ⟨c, hc⟩ := both_accepts (g := g) pk msg s
  refine ⟨_, hc.then fun ok => if ok then some s else none, fun x hx => ?_⟩
  split_ifs at hx with ok
  · cases hx; exact eq_true ok ▸ hc.2
  · cases hx
theorem gathers : Gathers := by
  intro g ok n m key msg pub W' Z f t H A e1 e2 e3
  obtain ⟨mu, hm⟩ := both_digest (g := g) f.pk msg
  obtain ⟨x, hx⟩ := both_pick (g := g) f.pk.A mu (Moulin.unpack W' + t.a.pub)
  obtain ⟨v, e⟩ := shareV_eq f msg t W' hm hx
  rw [e, Machine.gather, play_ora]
  dsimp only
  rw [← e1, hm.play, ← e2, show g (.expandA key.1) = f.pk.A by rw [e1], hx.play]
  rcases x with _ | p
  · rfl
  obtain ⟨s, ha, -⟩ := both_assemble (g := g) f.pk msg p W' t.a.pub t.ypub Z
  dsimp only [Option.map]
  rw [show liftVec MoulinTracked.Signer.Kit.size.lift₁ pub.1 0 = t.ypub from e3.symm, ha.play, Fixed.signature, value_eq ha.2]; rfl
omit set in
theorem playedKeys : PlayedKeys := ⟨playsKeying, playsJoin, stores, gathers⟩
end Refine.MoulinBlock
