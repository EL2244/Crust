import MoulinMajority.Sealed.Identify.Opens
import MoulinMajority.Sealed.Identify.Proof.OpensLists
import MoulinMajority.Sealed.Identify.Proof.OpensPool
/-! # A false response on the machines gives a broken key in the game -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common
open MoulinMajority.Sessions (mine share)
open MoulinMajority.Correct
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V : Type} {D : Form G V}

/-- The stored shares under the key lie on polynomials through one valid key, and each party stores one share. -/
def Intact (s : State G) (A : Mat) (key : KeyInfo) : Prop :=
  (∃ k, s.Consistent A key k) ∧ ∀ j y y', (j, key, y) ∈ s.stored → (j, key, y') ∈ s.stored → y = y'
/-- True values at 0 give the true response. -/
theorem response_true {g : Oracles} {v : Correct.Phase G} {E : Party G → OutputShares} {k : Pair} (word : v.image (g (.a v.key.rho)) v.τ = (g (.a v.key.rho)).app v.pub.1 + v.pub.2)
    (im : Common.image (g (.a v.key.rho)) k = v.key.t) (key : secretOf v.d.task.parties v.d.task.f E .key = keyAndGram (G.params v.key.committee).row k)
    {p wt} {ok : Prop} (hp : picksAt g v v.τ = some p) (hw : v.digits (g (.a v.key.rho)) v.τ = some wt) (tk : v.τ ∈ v.taken (picksAt g v))
    (cw : v.cw 0 = cut (0, 1536 * v.attempts.length) (signW (g (.a v.key.rho)) v.attempts (secretOf v.d.task.parties v.d.task.f E)))
    (cz : v.cz 0 = ofQ (byAttempt (v.taken (picksAt g v)) 1280 fun τ => nth (signZ (fun τ => (picksAt g v τ).map (·.c)) (secretOf v.d.task.parties v.d.task.f E) τ)))
    (acc : Accepted g (v.key.pk (g (.a v.key.rho))) v.msg (assemble (v.key.pk (g (.a v.key.rho))) wt p (v.z (picksAt g v) p)) → ok) :
    let σ := assemble (v.key.pk (g (.a v.key.rho))) wt p (v.z (picksAt g v) p)
    σ.z = (v.y E).1 + offset p.k + scale p.c (modq k.1) ∧ (Short (g (.a v.key.rho)) k (v.y E) p σ → ok) := by
  set A := g (.a v.key.rho) with hA
  have mem : v.τ ∈ v.attempts := (List.mem_filter.1 (List.mem_filter.1 tk).1).1
  have cw' (i : Fin (6 * 256)) : (v.cw 0 (1536 * v.attempts.idxOf v.τ + i)).2 =
      imageOf A (fun k => (secretOf v.d.task.parties v.d.task.f E (.nonce v.τ) k).2) i := by
    have lt : 1536 * v.attempts.idxOf v.τ + i.val < 1536 * v.attempts.length := by
      have := List.idxOf_lt_length_of_mem mem; have := i.2; nlinarith
    simp only [cw, cut, if_pos lt, signW, ofQ, byTry_at _ (idxOf?_get mem).2 (show i.val < 1536 from i.2), nth_fin]
  have cz' (i : Fin (5 * 256)) : (v.cz 0 (1280 * (v.taken (picksAt g v)).idxOf v.τ + i)).2 =
      (secretOf v.d.task.parties v.d.task.f E (.nonce v.τ) i).2 + scale p.c (fun k => (secretOf v.d.task.parties v.d.task.f E .key k).2) i := by
    simp only [cz, ofQ, byTry_at _ (idxOf?_get tk).2 (show i.val < 1280 from i.2), nth_fin, signZ, hp, Option.map_some, Option.getD_some]
  have hz : v.z (picksAt g v) p = (v.y E).1 + offset p.k + scale p.c (modq k.1) := by
    have e : (fun i : Fin (5 * 256) => (secretOf v.d.task.parties v.d.task.f E .key i).2) = modq k.1 := funext fun i => by
      have := i.2
      simp [key, keyAndGram, cut, flat, nth, modq, show i.val < 1280 by omega, show i.val < 2816 by omega]
    funext i
    simp only [Phase.z, Phase.y, Pi.add_apply, cz', e, both, Prod.fst_add]
    ring
  refine ⟨hz, fun sh => acc ?_⟩
  have hwt : wt = enc' 14 (A.app (v.y E).1 + (v.y E).2) := by
    rw [Phase.digits, (idxOf?_get mem).1, Option.map_some, Option.some.injEq] at hw
    rw [← hw, word]; refine congrArg (enc' 14) (funext fun i => ?_)
    simp only [cw', imageOf, Phase.y, Prod.fst_add, Prod.snd_add, Correct.app_add, Pi.add_apply]
    ring
  have pk : v.key.pk A = ⟨v.key.rho, A, high (Common.image A k)⟩ := by rw [im]; rfl
  have := Correct.honest g v.d.task.row v.key.rho A k v.msg (v.y E) p
  rw [hz, hwt, pk] at sh ⊢
  refine this (picked_iff.2 ?_) sh
  have lt : v.τ < 32 := by by_contra n; simp [picksAt, Ask.ans, n] at hp
  simp only [picksAt, Ask.ans, if_pos lt, ← hA, hw, Option.bind_some, hwt, pk] at hp
  exact hp
theorem reply_four {d d' : Transcript G} {l} (e : d'.past = l ++ d.past) (len : 4 ≤ d.past.length) : d'.reply 4 = d.reply 4 := by
  rw [Transcript.reply, Transcript.reply, e, List.reverse_append, List.getD_append _ _ _ _ (by rw [List.length_reverse]; omega)]
/-- What the relation gives for the processes that the event names. -/
theorem heard_of (hG : G.Ok) {w : Core.Both D} {m : ℕ} (h : w.Inv m) (ap : Core.Apart w.s.seen) {v : Correct.Phase G} {n : Party G → ℕ × ℕ} {o first S K i}
    (ht : v.d.task = .batch S v.key K) (hi : i ∈ v.d.task.parties \ G.corrupt) (told : Passed v (w.S.desk i) (n i).1 i)
    (all : ∀ j ∈ v.d.task.parties \ G.corrupt, SentAll v (w.S.desk j) (n j) first j (o j)) : v.d.task.Ok ∧
    ∃ b₂ b₃ b₅, ∀ j ∈ v.d.task.parties \ G.corrupt, Heard (Core.ora w.g) v o b₂ b₃ b₅ j ∧ (j, v.key, o j .key) ∈ w.S.recs := by
  have one (j) (hj : j ∈ v.d.task.parties \ G.corrupt) : ∃ b₂ b₃ b₅ : Message G, ∃ t x th H b e₁ e₂ e₃ e₄ e₅,
      w.Began j first t x th H b v.attempts v.msg ∧ w.Begun first j ∧ [e₅, e₄, e₃, e₂, e₁] <:+ w.fedX (first, j) ∧ t.afterCommit = v.d.task ∧
      (w.P t b v.attempts v.msg [e₁]).1.1 = .sent b₂ ∧ (w.P t b v.attempts v.msg [e₂, e₁]).1.1 = .sent b₃ ∧
      (w.P t b v.attempts v.msg [e₄, e₃, e₂, e₁]).1.1 = .sent b₅ ∧ (j, v.key, o j .key) ∈ w.S.recs ∧
      (∀ a ∈ (w.S.desk j).procs (n j).1, a.t = t ∧ a.memory.batch = (w.A t x H).2.batch) ∧ (∃ r, v.d.past = r :: b.transcript.past) ∧
      ∃ pool L c₂ c₃ c₅ gv, b.result = some (some pool) ∧
        Core.Six (Core.ora w.g) v.d.task j pool v.attempts v.msg (o j) e₂ e₃ e₅ b₂ b₃ b₅ L c₂ c₃ c₅ gv ∧
        ∃ y₁ y₂ y₃ y₄ y₅ y₆, L.map (·.2) = [y₆, y₅, y₄, y₃, y₂, y₁] ∧ y₂.toCoordinator = v.lw j ∧ y₅.entry j = v.lb j ∧ y₆.toCoordinator = v.lz j := by
    obtain ⟨a, ha, live, rfl, e, he, own, wt, task, past, y₁, y₂, y₃, y₄, y₅, y₆, lg, rest⟩ := all j hj
    obtain ⟨H, b, ts, msg, e₁, e₂, e₃, e₄, e₅, bg, bn, fed, said, rfl, sp⟩ :=
      h.ran (mem_sdiff.1 hj).2 ha live he wt (by simpa using congrArg List.length lg)
    have ld := bg.shape.1
    obtain ⟨pool, hpool⟩ := ld.2.2.2.2.2
    obtain ⟨-, own', -, task', -⟩ := Core.phase_form (o := Core.ora w.g) (ts := ts) (msg := msg) ld [e₅, e₄, e₃, e₂, e₁]
    obtain ⟨_, _, -, -, -, -, past'⟩ := said.form ld
    have hd : v.d.past = { request := (ts, msg) } :: b.transcript.past := by rw [← past, past', List.drop_left' (i := 5) Core.commons_length]
    obtain rfl : ts = v.attempts := by rw [Phase.attempts, hd]; rfl
    obtain rfl : msg = v.msg := by rw [Phase.msg, hd]; rfl
    have tk : b.transcript.task = v.d.task := task'.symm.trans task
    have af : a.t.afterCommit = v.d.task := ld.2.1.symm.trans tk
    have ow : b.own = o j := own'.symm.trans own
    obtain ⟨b₂, b₃, b₅, c₂, c₃, c₅, gv, m₂, m₃, m₅, six⟩ := Core.six ld hpool said
    rw [tk, ow] at six
    refine ⟨b₂, b₃, b₅, a.t, _, _, H, b, e₁, e₂, e₃, e₄, e₅, bg, bn, fed, af, m₂, m₃, m₅, ?_, fun a' u => by cases ha.symm.trans u; exact ⟨rfl, sp⟩, ⟨_, hd⟩,
      pool, _, c₂, c₃, c₅, gv, hpool, six, y₁, y₂, y₃, y₄, y₅, y₆, lg, rest⟩
    rw [← ow, Core.own_key bg.1.admit b bg.2.2.2.2.1]
    exact Core.share_stored bg.1.admit (af.trans ht) bg.2.2.1
  have : Nonempty (Message G) := ⟨{}⟩
  choose! b₂ b₃ b₅ one using one
  obtain ⟨t₀, x₀, th₀, H₀, b₀, _, _, _, _, _, bi, -, -, af₀, -, -, -, -, mem₀, -⟩ := one i hi
  obtain ⟨a₀, ha₀, β, hβ, κ₀, done₀, told⟩ := told
  obtain ⟨-, ⟨β', hβ', tr₀⟩, -⟩ := bi.pool
  rw [(mem₀ a₀ ha₀).2] at hβ
  cases hβ.symm.trans hβ'
  rw [(mem₀ a₀ ha₀).1, tr₀] at done₀
  have ld₀ := bi.shape.1
  refine ⟨af₀ ▸ ld₀.2.2.1.after hG, b₂, b₃, b₅, fun j hj => ?_⟩
  obtain ⟨t, x, th, H, b, e₁, e₂, e₃, e₄, e₅, bg, bn, fed, af, -, -, -, st, -, ⟨r, past⟩, pool, L, c₂, c₃, c₅, gv, hp, six, rest⟩ := one j hj
  obtain ⟨-, -, -, rfl, -, same, -⟩ := bg.same ap bi
  obtain ⟨len, -, tr, κ, S', key, K', done, ac, pl⟩ := bg.pool
  rw [same] at done₀
  cases Core.same_outputs hG ld₀.2.2.1 ld₀.2.2.2.1 len bi.2.2.1 bg.2.2.1 done₀ done
  cases (ac.symm.trans af).trans ht
  obtain ⟨pk, pa, im⟩ := pl pool (by rw [hp]; rfl)
  refine ⟨⟨pool, e₂, e₃, e₅, L, c₂, c₃, c₅, gv, six, pk, pa, fun τ hτ => ?_, fun k hk => ?_, rest⟩, st⟩
  · have live := (h.phases.opened _ _ _ _ _ _ _ _ _ bg (h.begun_said bn)).2.2.2.2.1 pool (by rw [hp]; rfl) τ hτ
    set d : Transcript G := ⟨t₀, (H.map Prod.fst).drop 2 ++ [({} : Broadcast G)]⟩
    have big : 4 ≤ d.afterCommit.past.length := by
      have : 16 ≤ Core.lockAt t₀ := by unfold Core.lockAt; split <;> omega
      by_cases z : d.task.slots = 0
      · rw [Transcript.after_plain z]; omega
      · have := Transcript.after_length z (by omega); omega
    have four : v.d.reply 4 = d.afterCommit.reply 4 := reply_four (l := r :: (H.map Prod.fst).take 2) (by rw [past, tr]; rfl) big
    rw [im, told] at live
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 fun z : v.told τ = none => live (by simp only [z, Option.map_none])
    funext k
    simp only [ReadyBatch.on, if_pos hτ, im, told, hy, Option.map_some, Option.getD_some, Phase.image, four, Transcript.after_t, d, af]
  obtain ⟨t', x', th', H', b', f₁, f₂, f₃, f₄, f₅, bk, -, fk, -, m₂, m₃, m₅, -⟩ := one k hk
  obtain ⟨rfl, -, -, rfl, -⟩ := bg.same ap bk
  rw [← af, Task.after_old] at hk
  exact ⟨h.heard ap bg bn (((List.suffix_append [e₅, e₄, e₃] _)).trans fed) nofun hk bk ((List.suffix_append [f₅, f₄, f₃, f₂] _).trans fk) rfl m₂,
    h.heard ap bg bn (((List.suffix_append [e₅, e₄] _)).trans fed) nofun hk bk ((List.suffix_append [f₅, f₄, f₃] _).trans fk) rfl m₃,
    h.heard ap bg bn fed nofun hk bk ((List.suffix_append [f₅] _).trans fk) rfl m₅⟩
theorem broken_of (hG : G.Ok) {w : Core.Both D} {m : ℕ} (h : w.Inv m) (ap : Core.Apart w.s.seen) (x : Named G)
    (bad : fixed (Core.ora w.g) (misled x w.S.log (mine w.S.recs) w.S.desk) true ≠ 0) :
    x.2.key ∈ w.B.log.pub.1 ∧ ¬ Intact w.z.2 (Core.ora w.g (.a x.2.key.rho)) x.2.key := by
  obtain ⟨p, wt, ok, hp, hw, tk, acc, _, o, ⟨⟨⟨S, K, ht⟩, mem, ⟨i, hi, told⟩, word, ⟨first, all⟩, fw, fb, fz⟩, -⟩, no⟩ := fails_spec bad
  generalize x.2 = v at *
  rw [h.static.log] at mem
  refine ⟨mem, fun ⟨⟨k, rng, pass, im, c, c0, hc⟩, one⟩ => no ?_⟩
  obtain ⟨good, b₂, b₃, b₅, T⟩ := heard_of hG h ap ht hi told all
  obtain ⟨cw, cz⟩ := lists_true hG good (fun j hj => (T j hj).1) fw fb fz
  obtain ⟨keep, hk⟩ := h.static.keep
  have kept : keep v.key := by
    rw [h.static.pub, h.static.kept, List.map_map] at mem
    obtain ⟨y, my, e⟩ := List.mem_map.1 mem
    rw [hk] at my
    exact e ▸ (List.mem_filter.1 my).2
  have home : v.d.task.committee = v.key.committee := by rw [ht]; rfl
  have line (j) (hj : j ∈ v.d.task.parties \ G.corrupt) : o j .key = curve v.d.task.f c (G.point j) := by
    have m := (T j hj).2
    rw [hk] at m
    rw [Task.f, home]
    exact one _ _ _ (List.mem_filter.1 m).1 (hc j (mem_sdiff.2 ⟨home ▸ good.1 (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩))
  refine ⟨k, ⟨rng, pass, im, c, c0, fun j hj => List.mem_map.2 ⟨(j, v.key, _), ?_, if_pos rfl⟩⟩,
    response_true word im ((curve_total hG good (.name .key) line).symm.trans c0) hp hw tk cw cz acc⟩
  rw [hk]; exact List.mem_filter.2 ⟨hc j hj, kept⟩
end MoulinMajority.Sealed.Identify
