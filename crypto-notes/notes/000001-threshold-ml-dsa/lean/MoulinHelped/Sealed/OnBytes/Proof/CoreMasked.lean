import MoulinHelped.Sealed.OnBytes.Proof.CorePhase
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V : Type} {D : Form G V}

/-- The key less its mask, from the coefficients c of the last list. -/
def maskedFrom (f : ℕ) (c : ℕ → Vals) : ℕ → Moulin.Fp := fun k => (cut (2816, 0) (fun k => c (k % (f + 1)) (k / (f + 1))) k).1
/-- The second message of the load lists one entry for all, and the list that answers it fixes the key less its mask. -/
def Tail (o : Oracles) (S : Finset (Party G)) (f : ℕ) : ℕ → PostCommit G (Option ReadyBatch) → Prop
  | n, .send s k => (n = 1 → s.lists = true ∧ (∀ y j j', (s.body y).entry j = (s.body y).entry j') ∧
      ∀ r l p, Hop.eval o (Sessions.asked (k r l)) = .done (some p) → ∃ c ∈ fit G.point S f l, p.maskedKey = maskedFrom f c) ∧ ∀ r l, Tail o S f (n + 1) (k r l)
  | n, .ask _ k => ∀ y, Tail o S f n (k y)
  | _, _ => True
variable {o : Oracles} {S : Finset (Party G)} {f : ℕ}
theorem tail_big {n} (h : 2 ≤ n) (p : PostCommit G (Option ReadyBatch)) : Tail o S f n p := by
  induction p generalizing n with
  | send s k ih => exact ⟨by omega, fun r l => ih r l (by omega)⟩
  | ask x k ih => exact fun y => ih y h
  | _ => trivial
theorem Tail.asked {n} {p : PostCommit G (Option ReadyBatch)} (h : Tail o S f n p) : Tail o S f n (Hop.eval o (Sessions.asked p)) := by
  induction p with
  | ask x k ih => rw [eval_asked]; exact ih _ (h _)
  | _ => exact h
theorem tail_loading (t : Task G) {i} (hi : i ∈ t.parties) (key word told) : Tail o t.parties t.f 0 (some <$> openMaskedKey t i key word told) := by
  refine ⟨nofun, fun r l => ?_⟩
  show Tail o t.parties t.f 1 (PartySteps.bind (PartySteps.bind (PartySteps.bind (fitted t.parties t.f l) _) _) _)
  unfold fitted
  rcases fit G.point t.parties t.f l with _ | own
  · trivial
  refine ⟨fun _ => ⟨by simpa using hi, fun _ _ _ => rfl, fun r' l' p e => ?_⟩, fun _ _ => tail_big le_rfl _⟩
  change Hop.eval o (Sessions.asked (PartySteps.bind (PartySteps.bind (PartySteps.bind (fitted t.parties t.f l') _) _) _)) = _ at e
  unfold fitted at e
  rcases u : fit G.point t.parties t.f l' with _ | c <;> rw [u] at e
  · cases e
  · refine ⟨c, rfl, ?_⟩
    change Hop.eval o (Sessions.asked (.ask _ _)) = _ at e
    rw [eval_asked] at e; cases e; rfl
variable {g : Fix G} {K : Keys G} {recs : Shares G} {t : Task G} {x x' : Sown G} {H H' : Hist G}
theorem tail_at (ad : Admits x.i (mine recs x.i) t) (H : Hist G) : ∀ c ∈ (batchAt D g K recs t x H).2.phases 0, ∀ k ∈ c.wait, ∀ s ∈ c.log.head?,
    Tail (ora g) t.holders t.f (H.length - lockAt t) (.send s.1 k) := by
  obtain ⟨ok, ⟨S, key, n, bt⟩, mem, sh⟩ := admits_iff.1 ad
  induction H with
  | nil => intro c v; have := ((sent_nil (D := D) (g := g) (K := K) ad).cases ad).elim (·.2.1) fun u => by have := u.1; unfold lockAt at this; split at this <;> simp at this
           rw [this] at v; cases v
  | cons e H ih =>
    obtain ⟨r, h⟩ := e
    by_cases q : r.request.1 ≠ []
    · rw [show batchAt D g K recs t x ((r, h) :: H) = _ from if_pos q]; exact nofun
    have st := (stage_at (D := D) (g := g) (K := K) ad H).2
    rw [show batchAt D g K recs t x ((r, h) :: H) = _ from if_neg q]
    generalize batchAt D g K recs t x H = y at ih st
    rcases st with ⟨len, p₀, a, s, k, ba, tr, w, hd, -, al, -⟩ | ⟨len, sg, bs, c, s, k, p₀, tr, res, w, hd, -, al⟩ | st
    · simp only [calm, eval_reply, ba, if_neg q, p₀, if_true, eval_before]
      rcases took_cases w hd r h (fun _ _ => true) with ⟨z, u, -⟩ | u <;> rw [u]
      · intro c v; cases p₀.symm.trans v
      have al' := al.2 r (if s.spread then h false else r.list)
      generalize k r _ = p at al'
      let a' := tookEarly x.i (coinsAt g t x H r) a r h
      have tr' : a'.transcript = ⟨t, ((r, h) :: H).map Prod.fst ++ [({} : Broadcast G)]⟩ := by simp only [a', tookEarly, tr]; rfl
      cases p with
      | ask z => exact z.elim
      | fail => intro c v; cases p₀.symm.trans v
      | send s' k' => intro c v; cases p₀.symm.trans v
      | done z =>
        have len' : H.length + 1 = lockAt t := by have := al'.1; omega
        obtain ⟨S', n', af⟩ : ∃ S' n', t.afterCommit = .batch S' key n' := by subst bt; rcases n with ⟨_, _ | _, _⟩ <;> exact ⟨_, _, rfl⟩
        have af' : a'.transcript.afterCommit.task = .batch S' key n' := by rw [Transcript.after_t, tr', af]
        have pa : a'.transcript.afterCommit.task.parties = t.holders := by rw [Transcript.after_t, tr', after_parties ad.2.1]
        have ld := (tail_loading (o := ora g) a'.transcript.afterCommit.task (pa ▸ al'.2) key (a'.transcript.afterCommit.reply 4).word z.revealed).asked
        rw [pa, show a'.transcript.afterCommit.task.f = t.f by rw [Transcript.after_t, tr', Task.after_f]] at ld
        simp only [onEarly]
        rw [commit_batch af', loading, List.length_cons, len', Nat.sub_self]
        generalize Hop.eval (ora g) _ = p at ld
        intro c v k' w' s' hd'
        cases v
        cases p <;> cases w'
        cases hd'; exact ld
    · obtain ⟨a, ba⟩ := Option.isSome_iff_exists.1 bs
      have tl := (ih c p₀ k w _ hd).2 r (if s.spread then h false else r.list)
      simp only [calm, eval_reply, ba, if_neg q, p₀, eval_after]
      rcases took_cases w hd r h (fun _ _ => true) with ⟨z, u, -⟩ | u <;> rw [u]
      · intro c v k' w'; cases v; cases w'
      have tl' := tl.asked
      dsimp only
      rw [List.length_cons, Nat.succ_sub len]
      generalize Hop.eval (ora g) _ = p at tl'
      intro c v k' w' s' hd'
      cases v
      cases p <;> cases w'
      cases hd'; exact tl'
    · rw [calm, rests st]
      intro c v k w
      rcases st with ⟨-, -, -, _, _, p, -, -, w'⟩ | st
      exacts [(by cases p.symm.trans v; cases w'.symm.trans w), (by cases (st.2.1 c v).1.symm.trans w)]
/-- The last message of the load, and what the reply to it gives. -/
theorem last_load (ad : Admits x.i (mine recs x.i) t) {e} (s : Sent D g K recs t x H) (h : ready (batchAt D g K recs t x (e :: H)).2) :
    lastOf (batchAt D g K recs t x H).2 0 = some (t.holders, true, false, msgAt D g K recs t x H) ∧
    (∀ k k', (msgAt D g K recs t x H).entry k = (msgAt D g K recs t x H).entry k') ∧
    ∀ a ∈ (batchAt D g K recs t x (e :: H)).2.phases 0, ∃ c ∈ fit G.point t.holders t.f e.1.list, maskedOf a = maskedFrom t.f c := by
  obtain ⟨len, -, -, -, -, c', pool, -, -, -, p', res', -⟩ := ready_stage ad s h
  have q : e.1.request.1 = [] := by_contra fun q => by rw [show batchAt D g K recs t x (e :: H) = _ from if_pos q] at p'; cases p'
  rcases s.cases ad with v | ⟨-, -, bs, c, s', k, p, -, res, w, hd, sn, al⟩
  · have := v.1; omega
  obtain ⟨a, ba⟩ := Option.isSome_iff_exists.1 bs
  have flat : s'.spread = false := Bool.eq_false_iff.2 fun v => by have := al.1.2.2.1.1 v; omega
  obtain ⟨li, en, nx⟩ := (tail_at (D := D) (g := g) (K := K) ad H c p k w _ hd).1 (by omega)
  have ms : msgAt D g K recs t x H = s'.body c.own := by rw [msgAt, sn]; rfl
  refine ⟨by simp only [lastOf, p, hd, Option.map_some, al.1.2.1, show s'.lists = true from li, flat, ms], fun _ _ => by rw [ms]; exact en .., fun b pb => ?_⟩
  cases p'.symm.trans pb
  rw [batch_cons q] at p'
  simp only [calm, eval_reply, ba, q, ne_eq, not_true, if_false, p, eval_after] at p'
  rcases took_cases w hd e.1 e.2 (fun _ _ => true) with ⟨z, u, -⟩ | u <;> rw [u] at p'
  · cases p'; cases res.symm.trans res'
  dsimp only at p'
  rw [flat, if_neg Bool.false_ne_true] at p'
  have nx' := nx e.1 e.1.list
  generalize Hop.eval (ora g) _ = y at p' nx'
  cases p'
  cases y with
  | done b => cases res'; obtain ⟨c, u, v⟩ := nx' _ rfl; exact ⟨c, u, v⟩
  | _ => cases res.symm.trans res'
/-- Two lists that fit and agree on the honest holders have the same coefficients. -/
theorem fit_same (hG : G.Ok) (ok : t.Ok) (bt : Batched t) {l l' : Party G → Vals} {c c'} (h : fit G.point t.holders t.f l = some c)
    (h' : fit G.point t.holders t.f l' = some c') (u : ∀ k ∈ t.holders \ G.corrupt, l k = l' k) : ∀ n ≤ t.f, c n = c' n := fun n hn => by
  have ok' := ok.after hG
  have many := honest_more hG ok' (by obtain ⟨S, key, K, e⟩ := bt; obtain ⟨_, u, -⟩ := Task.after_batch e; rw [u]; rfl)
  have inj := old_injOn hG ok'
  rw [Task.after_old] at many inj; rw [Task.after_f] at many
  have nodes : Set.InjOn G.point (t.holders \ G.corrupt : Finset _) := inj.mono (by exact_mod_cast sdiff_subset)
  rw [← coef_of_curve nodes (fun j _ => (hG.1 j).2) many c hn, ← coef_of_curve nodes (fun j _ => (hG.1 j).2) many c' hn]
  exact sum_congr rfl fun j m => by rw [← fit_spec h j (mem_sdiff.1 m).1, ← fit_spec h' j (mem_sdiff.1 m).1, u j m]
/-- Lemma 3 for the last reply: the key less its mask is the same for all who pass it on the entries of the honest holders. -/
theorem masked_eq (hG : G.Ok) (ad : Admits x.i (mine recs x.i) t) (ad' : Admits x'.i (mine recs x'.i) t) {e e'} (s : Sent D g K recs t x H)
    (s' : Sent D g K recs t x' H') (h : ready (batchAt D g K recs t x (e :: H)).2) (h' : ready (batchAt D g K recs t x' (e' :: H')).2)
    (u : ∀ k ∈ t.holders \ G.corrupt, e.1.list k = e'.1.list k) :
    ∀ a ∈ (batchAt D g K recs t x (e :: H)).2.phases 0, ∀ a' ∈ (batchAt D g K recs t x' (e' :: H')).2.phases 0, maskedOf a = maskedOf a' := fun a p a' p' => by
  obtain ⟨c, f, e₁⟩ := (last_load ad s h).2.2 a p
  obtain ⟨c', f', e₂⟩ := (last_load ad' s' h').2.2 a' p'
  have := fit_same hG ad.1 (admits_iff.1 ad).2.1 f f' u
  rw [e₁, e₂]; unfold maskedFrom
  rw [show (fun k => c (k % (t.f + 1)) (k / (t.f + 1))) = fun k => c' (k % (t.f + 1)) (k / (t.f + 1)) from
    funext fun k => by rw [this _ (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))]]
theorem Sent.unready (ad : Admits x.i (mine recs x.i) t) (s : Sent D g K recs t x H) : ¬ ready (batchAt D g K recs t x H).2 := fun h => by
  obtain ⟨b, s⟩ := s; rw [(ready_cases ad h).2.2.1] at s; cases s
theorem Sent.word (ad : Admits x.i (mine recs x.i) t) (s : Sent D g K recs t x H) :
    wordAt D g K recs t x H = msgAt D g K recs t x H ∧ echoAt (batchAt D g K recs t x H).2 = echoOf (batchAt D g K recs t x H).2 :=
  ⟨if_neg (s.unready ad), if_neg (s.unready ad)⟩
theorem ready_word (h : ready (batchAt D g K recs t x H).2) : echoAt (batchAt D g K recs t x H).2 = ∅ ∧ (∀ c, (wordAt D g K recs t x H).seeds c = none) ∧
    ∀ k, (wordAt D g K recs t x H).entry k = 0 := by
  refine ⟨if_pos h, fun c => ?_, fun k => ?_⟩ <;> rw [wordAt, if_pos h] <;> split <;> rfl
/-- The ended load with its term. -/
theorem loaded_armed (ad : Admits x.i (mine recs x.i) t) {e} (s : Sent D g K recs t x H) (h : ready (batchAt D g K recs t x (e :: H)).2) {a rid}
    (p : ((batchAt D g K recs t x (e :: H)).2.phases 0).map (armed g K t x.i rid) = some a) : Loaded t x.i a := by
  obtain ⟨len, -, -, -, -, c, pool, S, key, k, pc, res, -, pa, ta, af, -⟩ := ready_stage ad s h
  rw [pc] at p; cases p
  rcases s.cases ad with v | v
  · have := v.1; omega
  exact ⟨pa, ta.trans af.symm, ad.1, (admits_iff.1 ad).2.1, v.2.1, pool, res⟩
end MoulinHelped.Sealed.OnBytes.Core
