import MoulinMajority.Sealed.OnBytes.Chosen.Witness.SignsInner
import MoulinMajority.Sealed.OnBytes.Chosen.Witness.SignsKey
/-! # The steps of a process in the batch and in the phase -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Run (Tri Sit zeros commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Run (ownOf outOf)
open MoulinMajority.Witness (servedLog servedW)
open MoulinMajority.Linking (Follows)
open MoulinMajority.Sealed.Seen (eval_send eval_asked)
variable {S : Plot} {U : Sequel} {j : Sit} {n : ℕ} {m : Memory Tri} {a : (x : Wish Tri) → x.Ans} {κ : Ring Tri}

abbrev wants (a : (x : Wish Tri) → x.Ans) (κ : Ring Tri) : (x : Want Tri) → x.Ans := fun x => a (.old κ x)
theorem eval_olds {α : Type} (p : Steps Tri α) : eval a (old κ p) = eval (wants a κ) p := eval_via ..
theorem eval_inner (w : (x : Want Tri) → x.Ans) (p : Proc Tri) (l c old new k x) {u y m'}
    (h : eval (fun z => eval w (needs j (formOf W) p.rid old (faceOf p.memory k) z)) (MoulinMajority.Sessions.step (formOf W).level j l c p.memory k x) = ((u, y), m')) :
    ∃ tags, eval w (p.inner j (formOf W) l c old new k x) = ((u, tags), m') := by
  unfold Proc.inner
  rw [eval_bind, eval_via, h]
  cases u <;> dsimp only <;> (try split_ifs) <;> exact ⟨_, by rw [eval_bind, eval_pure]⟩
theorem ev_ite' {w : (x : Want Tri) → x.Ans} {α β : Type} {c : Prop} {d : Decidable c} {p q : Steps Tri α} {f : α → Steps Tri β} {v} (h : eval w (@ite _ c d p q) = v) :
    eval w (@ite _ c d (p >>= f) (q >>= f)) = eval w (f v) := by subst h; split_ifs <;> exact eval_bind ..
theorem HoldsB.shows (h : HoldsB S U n j m) : m.batch.isSome ∧ ready m = false ∧ (∀ p : Proc Tri, p.memory = m → p.waits) ∧ lastEntry j m = (U.B n j).entry j ∧
    (faceOf m 0).task = tB S.key ∧ (faceOf m 0).past.length = n ∧ ∀ r ∈ (faceOf m 0).past, r.request.1 = [] := by
  unfold HoldsB at h
  split_ifs at h with c
  · obtain ⟨b, s, k, rfl, fl, -⟩ := h
    refine ⟨rfl, rfl, fun p e => by simp [Proc.waits, e, fl.wait], by simp [lastEntry, fl.head], ?_⟩
    simp only [faceOf, if_true, faceAt, fl.head]; exact ⟨fl.task, fl.len, fl.quiet⟩
  · obtain ⟨x, b, s, k, bt, -, ph, -, fl, rs, -⟩ := h
    rw [show 17 + (n - 17) = n by omega] at fl
    refine ⟨by simp [bt], by simp [ready, ph, rs], fun p e => by simp [Proc.waits, e, ph, fl.wait], by simp [lastEntry, ph, fl.head], ?_⟩
    simp only [faceOf, ph, faceAt, fl.head]; exact ⟨fl.task, fl.len, fl.quiet⟩
variable (S U) in
/-- The process of party j after n steps under the identifier of the batch. -/
structure Stand (n : ℕ) (j : Sit) (p : Proc Tri) : Prop where
  (task : p.t = tB S.key) (live : p.live = true) (parts : p.parts = partsB) (age : p.age = n) (fresh : n = 0 → p.memory = {} ∧ p.nonce = 0 ∧ p.past = [])
  (named : 1 ≤ n → p.rid = one ∧ p.th = 0) (batch : 1 ≤ n → n < 19 → p.past.length + 1 = n ∧ HoldsB S U n j p.memory)
  (ready : n = 19 → ReadyB S U j p.memory) (wave : 20 ≤ n → WaveB S U (n - 20) j p.memory)
variable (S U) in
def feedB (n : ℕ) (j : Sit) : Feed := if n < 19 then .reply (replyB S.key (U.B n) n j) else if n = 19 then .sign 0 request else .online 0 (replyW S.key (U.BW (n - 20)) (n - 20) j)
theorem takesB (ok : U.Ok S) (form : FormNext) (q : Calm S.g S.T U.T j a) (hn : n < 25) {p : Proc Tri} (h : Stand S U n j p) {armed} (ar : 19 ≤ n → armed = [asked S.key]) :
    let l := [(j, S.key, U.v j)]
    ∃ w b, eval (wants a κ) (p.take j (formOf W) l armed (eval (wants a κ) (p.reads j (formOf W) l (feedB S U n j)))) = some (w, b) ∧ b.depth ≠ 0 ∧
      Stand S U (n + 1) j { b with age := p.age + 1 } ∧ (19 ≤ n → ∃ tags, w = .clear (U.BW (n - 19) j) tags) := by
  intro l
  have hs (x) (h : ∀ t u, x ≠ Hashed.rid t u) : eval (wants a κ) (want (.hash x)) = (0 : Dig) := q.hash κ x fun t u e => (h t u e).elim
  obtain ⟨t, src, nn, ps, rid, fst, th, past, age, live, mem, ph⟩ := p
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
  dsimp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  subst h₁ h₂ h₃ h₄
  unfold feedB
  rcases Nat.eq_zero_or_pos age with rfl | pos
  · obtain ⟨rfl, rfl, rfl⟩ := h₅ rfl
    obtain ⟨list, rd, l₀⟩ := form.first S.key ⟨tB S.key, src, 0, partsB, rid, fst, th, [], 0, true, {}, ph⟩ j l (U.B 0) rfl rfl
    rw [if_pos (by omega), rd, eval_pure]
    unfold Proc.take; dsimp only
    rw [if_neg (by simp), if_pos (by rfl), Proc.begin, eval_bind, hs _ (fun _ _ e => by cases e), if_neg (by simp [l₀]), eval_bind,
      show eval (wants a κ) (want (.hash (.rid _ _))) = one from q.named κ _ _ rfl (by simp [Task.parties]; rfl), eval_bind, hs _ (fun _ _ e => by cases e), eval_bind]
    let p₁ : Proc Tri := ⟨tB S.key, src, 0, partsB, one, 0, 0, [], 0, true, {}, ph⟩
    obtain ⟨b, y, m', e, hd⟩ := begin_at (g := fun z => eval (wants a κ) (needs j (formOf W) one 0 (faceOf {} 0) z)) (level := (formOf W).level) (c := 0) ok fun i out => by
      cases out <;> exact (eval_bind ..).trans ((congrArg (fun k => a (.old κ (.pub (.streams k _ _)))) (q.runKey κ i)).trans (q.streams ..))
    obtain ⟨tags, e'⟩ := eval_inner (wants a κ) p₁ l 0 0 0 0 _ e
    erw [e']
    simp only [eval_bind, eval_pure]
    exact ⟨_, _, rfl, by simp [Proc.depth, hd.shows.1], ⟨rfl, rfl, rfl, rfl, nofun, fun _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, hd⟩, nofun, nofun⟩, nofun⟩
  obtain ⟨rfl, rfl⟩ := h₆ pos
  let x : Proc Tri := ⟨tB S.key, src, nn, partsB, one, fst, 0, past, age, true, mem, ph⟩
  show ∃ w b, eval _ (x.take j _ l armed (eval _ (x.reads j _ l _))) = _ ∧ _
  have ora (o f) (z) : eval (wants a κ) (needs j (formOf W) one o f (.ora z)) = S.g z := q.ora ..
  split_ifs with c₁ c₂
  · obtain ⟨len, hd⟩ := h₇ pos c₁
    obtain ⟨bt, rdy, wt, le, f₁, f₂, f₃⟩ := hd.shows
    have dp : x.depth = age := by simp only [x, Proc.depth, bt, if_true, len]
    obtain ⟨r, list, own, rd, fit, rq, l₀⟩ := form.later S.key x j l (U.B age) age (wants a κ) rfl dp pos c₁ rdy le (q.audit κ)
    have hc : nth (eval (wants a κ) (x.coins j r.sid) j) = 0 := by
      unfold Proc.coins; split_ifs
      · rw [eval_bind, eval_map, eval_each]
        funext k; unfold nth; split_ifs
        exacts [(eval_map ..).trans (q.dither ..), rfl]
      · funext k; unfold nth; split_ifs <;> rfl
    obtain ⟨u, y, m', e, hd'⟩ := reply_at (g := fun z => eval (wants a κ) (needs j (formOf W) one 0 (faceOf mem 0) z)) (level := (formOf W).level) ok (ora _ _) pos c₁ hd fit rq hc
      fun i e late past ne u => by
        obtain ⟨v, sv, v₁, v₂⟩ := form.said S.key (faceOf mem 0) (U.B age) j i e ok.home f₁ (f₂ ▸ c₁) f₃ ne (f₂ ▸ u)
        show a (.old κ (.check i 0 (W.said (faceOf mem 0) i e) 0)) = true
        rw [sv]; exact q.check _ _ _ _ v₁ v₂
    obtain ⟨tags, e'⟩ := eval_inner (wants a κ) x l _ 0 0 0 _ e
    have sm : eval (wants a κ) (if x.depth = 1 then pure (if age ≤ 1 then none else some (0 : Mark)).isNone else
        (if age ≤ 1 then none else some (0 : Mark)).elim (pure false) fun y => want (.due 0 (taggers (tB S.key) x.depth) y) : Steps Tri Bool) = true := by
      rw [dp]
      by_cases u : age = 1
      · rw [if_pos u, if_pos u.le]; rfl
      · rw [if_neg u, if_neg (by omega)]; exact q.due ..
    rw [rd]
    unfold Proc.take; dsimp only
    rw [if_neg (by simp [x]), if_pos (wt _ rfl), Proc.reply, eval_bind, hs _ (fun _ _ e => by cases e), if_neg (not_not.2 l₀)]
    dsimp only
    erw [ev_ite' sm]
    rw [if_neg (by simp [rq]), eval_bind, hs _ (fun _ _ e => by cases e), eval_bind, eval_bind]
    erw [e']
    split_ifs at hd' with c₃
    · obtain ⟨⟨b, rfl⟩, hd'⟩ := hd'
      simp only [eval_bind, eval_pure]
      exact ⟨_, _, rfl, by simp [Proc.depth, hd'.shows.1], ⟨rfl, by simp [x, Task.signers, Task.parties, Task.slots], rfl, rfl, nofun, fun _ => ⟨rfl, rfl⟩,
        fun _ _ => ⟨congrArg (· + 1) len, hd'⟩, by omega, by omega⟩, by omega⟩
    · obtain ⟨rfl, hd'⟩ := hd'
      have ⟨_, _, b₁, _, b₂, _, _, b₃, _⟩ := hd'
      dsimp only
      rw [if_pos (by simp [ready, b₂, b₃]), eval_pure]
      exact ⟨_, _, rfl, by simp [Proc.depth, b₁], ⟨rfl, rfl, rfl, rfl, nofun, fun _ => ⟨rfl, rfl⟩, by omega, fun _ => hd', by omega⟩, by omega⟩
  · subst c₂
    have hd := h₈ rfl
    have ⟨_, _, _, _, b₂, _, _, b₃, _⟩ := hd
    obtain ⟨y, m', e, hd'⟩ := sign_at (g := fun z => eval (wants a κ) (needs j (formOf W) one 0 (faceOf mem 1) z)) (c := 0) ok (ora _ _) hd
    obtain ⟨tags, e'⟩ := eval_inner (wants a κ) x l 0 0 0 1 _ e
    have ⟨_, _, _, _, b₁, _⟩ := hd'
    rw [form.sign S.key x j _ rfl rfl, eval_pure]
    unfold Proc.take; dsimp only
    rw [if_neg (by simp [x]), if_pos ⟨by simp [ready, x, b₂, b₃], by rw [ar le_rfl]; exact .head _⟩]
    show ∃ w b, eval _ (want (.hash (.opening 0 [0] [])) >>= _) = _ ∧ _
    rw [eval_bind, hs _ (fun _ _ e => by cases e), eval_bind]
    erw [e']
    exact ⟨_, _, rfl, by simp [Proc.depth, b₁], ⟨rfl, rfl, rfl, rfl, nofun, fun _ => ⟨rfl, rfl⟩, by omega, by omega, fun _ => hd'⟩, fun _ => ⟨_, rfl⟩⟩
  · have hd := h₉ (by omega)
    obtain ⟨n, rfl⟩ : ∃ n, age = 20 + n := ⟨age - 20, by omega⟩
    rw [Nat.add_sub_cancel_left] at hd ⊢
    have ⟨_, b₀, s₀, k₀, _, _, p₀, _, _, e₀, w₀, hd₀, ph₀, _⟩ := hd
    have fc : faceOf mem 1 = faceAt b₀ := by simp only [faceOf, p₀]
    obtain ⟨b, p1, ⟨k, wt⟩, ⟨z, hz⟩, y, m', e, hd'⟩ := online_at (g := fun z => eval (wants a κ) (needs j (formOf W) one (ph 0).2 (faceOf mem 1) z)) (level := (formOf W).level) (c := 0)
      ok (ora _ _) (by omega) hd fun i late past ne => by
        obtain ⟨v, sv, v₁, v₂⟩ := form.saidW S.key (faceAt b₀) (U.BW n) n j i ok.home ph₀ (by omega) ne
        show a (.old κ (.check i _ (W.said (faceOf mem 1) i _) 0)) = true
        rw [fc, sv]; exact q.check _ _ _ _ v₁ v₂
    obtain ⟨tags, e'⟩ := eval_inner (wants a κ) x l 0 (ph 0).2 0 1 _ e
    obtain ⟨s', k', e₁, -, -, nx⟩ := ok.wave n (by omega) j
    cases e₀.symm.trans e₁
    have ⟨_, _, _, _, b₁, _⟩ := hd'
    rw [form.online S.key x j l b₀ (U.BW n) n s₀ k₀ ok.home rfl p₀ w₀ hd₀ ph₀ (by omega) (nx (by omega)).1, eval_pure]
    unfold Proc.take; dsimp only
    rw [if_neg (by simp [x])]
    have al : only x.t.signers (gotW S.key (U.BW n) n j) = gotW S.key (U.BW n) n j := funext fun i => if_pos (by simp [x, Task.signers, Task.parties, Task.slots])
    simp only [Proc.online, show x.memory.phases (0 + 1) = some b from p1, wt, hz, al]
    rw [eval_bind, hs _ (fun _ _ e => by cases e), eval_bind]
    erw [e']
    exact ⟨_, _, rfl, by simp [Proc.depth, b₁], ⟨rfl, rfl, rfl, rfl, by omega, fun _ => ⟨rfl, rfl⟩, by omega, by omega, fun _ => by
      rw [show 20 + n + 1 - 20 = n + 1 by omega]; exact hd'⟩, fun _ => ⟨tags, by rw [show 20 + n - 19 = n + 1 by omega]; rfl⟩⟩
end MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen
