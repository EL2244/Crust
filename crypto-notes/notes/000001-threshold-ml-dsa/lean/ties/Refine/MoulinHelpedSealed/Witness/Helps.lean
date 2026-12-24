import Refine.MoulinHelpedSealed.Witness.Run
import Refine.MoulinHelpedSealed.Witness.Forks
import Refine.MoulinHelpedSealed.Proof.Roles
/-! # A helper opens six rounds on the code, and a reply of false form erases its batch -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof
open MoulinHelped.Sessions (types holding)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros commonOf privateOf)
open Refine.Helped (Tables Sound RoundOk Laid)
open MoulinHelped.Sealed.OnBytes.Run (flat_le common_le rd_facts bf_eq)
variable {G : Setup} {V α β : Type}

open MoulinHelped.Sealed.OnBytes.Run (helping Opened stepAt orderAt eval_link eval_mem)
open Common.Hop (eval_bind eval_pure eval_map eval_via)
theorem via_helps (wide : System.Platform.numBits = 64) (N : Setting Tri Unit) {key : KeyInfo} (hk : key.committee = 0) {task : Bytes} (ht : task.length < 2 ^ 10) (B) :
    (helps key task B).via (passed N) = helping N key task B := by
  have so : Sound (tb key) := ⟨MoulinHelped.ByteMove.Two.trio_ok, ByteMove.Two.Script.Kind.ok (.inr ⟨key, hk, rfl⟩), wide⟩
  let link (n m : ℕ) : Link Tri :=
    { party := ⟨0, by decide⟩, task := tb key, parts := [], runBelow := .inl 0, first := 0, keys := 0, n := n, attempts := m, live := 1, fast := true }
  have batch (n) (hn : n ∈ List.range 19) (j) : (framed (tb key) ((tb key).rounds.getD n []) (B n) j).length < 2 ^ 50 :=
    have f := rd_facts hk n (List.mem_range.1 hn)
    framed_short (l := link n 0) (Refine.Helped.roundOk_session so rfl (.inl rfl)) _ j ((common_le (.inr ⟨key, hk, rfl⟩) f.2.1).trans_lt f.1)
  have maps {γ δ : Type} {f g : γ → Net N δ} : ∀ {l : List γ}, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g := by
    intro l h
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.mapM_cons, List.mapM_cons, h a (.head _), ih fun a m => h a (.tail _ m)]
  unfold helps helping
  simp only [Hop.via_bind, via_mapM]
  refine congrArg₂ _ (via_atAll N 0 fun _ => ht.trans (by norm_num)) (funext fun _ => congrArg₂ _ (maps fun n hn => via_atAll N 0 fun j => ?_) (funext fun a => via_atAll N 0 fun _ => ?_))
  · have := batch n hn j; show List.length (framed (tb key) ((tb key).rounds.getD n []) (B n) j ++ _ ++ _) < _; simp only [List.length_append, zeros, List.length_replicate]; split <;> omega
  · show List.length _ < _; decide +kernel
/-- A reply in a phase that counts as a step meets a ready batch and leaves one. -/
theorem marked_ready (N : Setting G V) (X : Tables) (i store) (d : Bench G V) (p) (s : Seat G) (k y z) (h : feeds N X i store d p s (.online k y) = some z) (m : z.1.2 ≠ none) :
    (∃ b ph, s.stands = .ready b ph) ∧ ∃ s' b ph, z.2.procs p = some s' ∧ s'.stands = .ready b ph := by
  rcases e : s.stands with _ | ⟨b, ph⟩ | _ <;> simp only [feeds, e] at h
  · cases h; exact (m rfl).elim
  · refine ⟨⟨b, ph, rfl⟩, ?_⟩
    split at h
    · obtain ⟨_, h⟩ := after_some h; split at h <;> cases h <;> exact ⟨_, _, _, update_self .., rfl⟩
    · obtain ⟨_, h⟩ := after_some h; split at h <;> cases h <;> exact ⟨_, _, _, update_self .., rfl⟩
    · cases h; exact (m rfl).elim
  · cases h; exact (m rfl).elim
theorem short_nil : Short (G := G) (V := V) (.inr (.feed 0 (.online 0 []))) := show ([] : Bytes).length < 2 ^ 60 by norm_num
theorem spoiled {N : Setting Tri Unit} (o) {key j a} {c : Config (onBytes N)} (honest : ¬ c.log.Corrupt j) (hp : (c.state j).2.procs 0 = some a) (h : Opened N key j a) :
    ∃ m c' a', Hop.eval o ((passed N (.step j 0 (.inr (.feed 0 (.online 0 []))))).serve (Model.static fun c => c.T - 1 : Model (onBytes N)).answer c) = (some (.nothing, some m), c') ∧
      (c'.state j).2.procs 0 = some a' ∧ a'.live = false := by
  let x : Command (types Tri Unit) ⊕ Bid := .inr (.feed 0 (.online 0 []))
  have e : Hop.eval o ((Run.game N).answer (.step j 0 x) c) = (some ((stepAt o c j x).1, []),
      ⟨c.log.add (.step j 0 x (stepAt o c j x).1 []), update c.state j ((c.state j).1, (stepAt o c j x).2), ()⟩) := by
    rw [Model.answer, if_pos ⟨honest, trivial, nofun⟩, eval_bind, eval_bind, eval_link, eval_bind, eval_map, eval_via, eval_via]
    dsimp only [eval_pure, stepAt, orderAt]; congr!
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h.2.2.2.1
  have st : stepAt o c j x = ((.nothing, some (a.t, a.rid, a.age)), { (c.state j).2 with procs := update (c.state j).2.procs 0 (some { a with live := false, age := a.age + 1 }) }) := by
    have d : ({ a with live := false } : Proc Tri).depth ≠ 0 := h.2.1
    rw [stepAt, show orderAt o c j x = .inr (.feed 0 (.online 0 [])) from rfl]
    simp only [Desk.step, Desk.give, hp, Option.elim_some, h.2.2.2.2, eval_bind, eval_pure, Proc.take, h.2.2.1, not_true, if_false, Proc.spoil, zero_add, hb, Option.map_some,
      if_neg d, Option.any_some, Proc.falls, Bool.false_eq_true, printed]
  refine ⟨(a.t, a.rid, a.age), ⟨c.log.add (.step j 0 x (stepAt o c j x).1 []), update c.state j ((c.state j).1, (stepAt o c j x).2), ()⟩,
    { a with live := false, age := a.age + 1 }, ?_, ?_, rfl⟩
  · rw [passed, if_pos short_nil]
    exact (eval_bind ..).trans (by rw [e, st]; rfl)
  · dsimp only; rw [update_self, st]; exact update_self (β := fun _ => Option (Proc Tri)) 0 _ (c.state j).2.procs
theorem helps_holds : HelpsOnCode := fun wide => by
  have suits (N : Setting Tri Unit) (h : N.home = 0) (e : N.committee = cohort) :
      Refine.Helped.Formed (Tri.threshold N.home) #(Tri.members N.home) (Tri.f N.home) N.committee := by
    rw [h, e, MoulinHelped.ByteMove.Two.trio_on0, card_univ, Fintype.card_fin]; exact cohort_formed
  obtain ⟨N, o, key, task, B, W, r, ⟨home, com, named, hk, ht, hr⟩, -, fits, run⟩ := Run.signs_at cohort fun N h e =>
    (Suits.apart (N := ⟨N.driver, N.level, N.home, N.committee, fun _ => zeros 64⟩) ⟨tri_laid, suits N h e, fun _ => List.length_replicate, wide⟩ :)
  have hN : Suits N := ⟨tri_laid, suits N home com, named, wide⟩
  let X : Tables := ⟨fun f => o (.inr (.inl f)), fun z => o (.inl z), Refine.Helped.Witness.scheme, 0, fun _ => Classical.arbitrary _, 0, 0⟩
  let e (x : Point Tri) : x.Ans := o (.inr (.inr x))
  have eo : tab X e = o := funext fun z => by rcases z with _ | _ | _ <;> rfl
  obtain ⟨z, m, budget, words⟩ := (run o ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩).2
  rw [Model.play, Hop.fixed_bind] at m
  obtain ⟨y, my, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  rw [fixed_setup] at my
  have good := setup_good (N := N) _ y my
  let store (i : Sit) := (y.2.1 i).1
  have F (i) : (at' X e store N i).Good := ⟨hN, Refine.Helped.Witness.sized, (good i).2.1, (good i).2.2⟩
  let R (i) := Online.ReadyAt (at' X e store N i) (Online.Quick (at' X e store N i))
  choose A hO hB using fun i => batch_holds Tri Unit _ (F i) (R i) fun b a H c p h e => .inl ⟨H, c, p, Online.held_of h, fun k => ⟨e k, h.quick k⟩⟩
  have hS (i) := signsAt (F i) (A i)
  rw [← via_helps wide N hk ht B, ← eo, show Tri.corrupt = ∅ from rfl, toList_empty] at m
  obtain ⟨w, mw, rel⟩ := follows (store := store) hO hB hS _ ⟨⟨y.1, []⟩, store, fun _ => {}, false⟩ _ ⟨rfl, rfl, rfl, fun _ => rfl, fun i => by
    show Fixed.Mirrors _ _ {} (y.2.1 i).2
    rw [(good i).1]; exact ⟨rfl, fun _ => .none⟩⟩ z m
  refine ⟨N, X, key, task, B, hN, Refine.Helped.Witness.sized, fits, ⟨⟨2, by decide⟩, mem_sdiff.2 ⟨mem_univ _, by rw [Run.signers_eq]; decide⟩⟩, y, by rw [fixed_setup]; exact my,
    (z.1, w), mw, rel.sound, rel.log ▸ budget, fun j => ?_⟩
  obtain ⟨honest, said⟩ := words j
  split_ifs at said ⊢
  · exact said
  obtain ⟨said, a, hp, op⟩ := said
  obtain ⟨mk, c₁, a', ev, hp', dead⟩ := spoiled (tab X e) honest hp op
  obtain ⟨c', e₁, rel'⟩ := moved hO hB hS (.step j 0 (.inr (.feed 0 (.online 0 [])))) rel
  have same := eval_mem (tab X e) ((passed N (.step j 0 (.inr (.feed 0 (.online 0 []))))).serve (Model.static fun c => c.T - 1 : Model (onBytes N)).answer z.2)
  rw [e₁, ev, PMF.mem_support_pure_iff] at same
  obtain ⟨ew, rfl⟩ := Prod.mk.inj same
  have seat {w : World N} {c} (rel : Rel store A R w c) {a s b ph} (u : (c.state j).2.procs 0 = some a) (v : (w.bench j).procs 0 = some s) (x : s.stands = .ready b ph) : b.dropped = !a.live := by
    have at0 := (rel.desks j).2 0
    rw [u, v] at at0
    cases at0 with
    | some q =>
      have hr := q.2.2.2
      rw [x] at hr
      obtain ⟨H, c, p, h, -⟩ | ⟨lv, gone⟩ := hr
      · obtain ⟨_, k, -⟩ := h.code
        rw [k.live, h.live]; rfl
      · rw [gone.1, lv]; rfl
  have at0 := (rel.desks j).2 0
  rw [hp] at at0
  obtain ⟨s, hs⟩ : ∃ s, (w.bench j).procs 0 = some s := by
    generalize (w.bench j).procs 0 = q at at0
    cases at0; exact ⟨_, rfl⟩
  have hon : ¬ w.log.Corrupt j := fun u => by
    rw [rel.log] at u
    obtain ⟨x, mx, ex⟩ := List.mem_map.1 u
    cases x <;> cases ex
    exact honest mx
  obtain ⟨v, hv, e₂, e₃⟩ : ∃ v, feeds N X j (w.store j) (w.bench j) 0 s (.online 0 []) = some v ∧ v.1 = (.nothing, some mk) ∧
      (World.move X (.step j 0 (.inr (.feed 0 (.online 0 [])))) w).2.bench j = v.2 := by
    simp only [World.move, step, hs, Option.elim_some] at ew ⊢
    rw [if_pos ⟨short_nil, hon, by simp⟩] at ew ⊢
    cases q : feeds N X j (w.store j) (w.bench j) 0 s (.online 0 []) with
    | none => rw [q] at ew; cases ew
    | some v => rw [q] at ew; exact ⟨v, rfl, (Option.some.inj ew).symm, update_self ..⟩
  obtain ⟨⟨b, ph, st⟩, s', b', ph', hs', st'⟩ := marked_ready N X j _ _ 0 s 0 [] v hv (by rw [e₂]; nofun)
  refine ⟨said, ⟨s, b, ph, hs, st, by rw [seat rel hp hs st, op.2.2.1]; rfl⟩, by rw [← ew]; rfl, rel'.sound, s', b', ph', e₃ ▸ hs', st', ?_⟩
  rw [seat rel' hp' (e₃ ▸ hs') st', dead]; rfl
end Refine.MoulinHelpedSealed
