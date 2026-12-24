import Rime.Mldsa87.Witness.Live.CtlSpec
import Rime.Witness.Live.SignRuns
noncomputable section
namespace Rime.Mldsa87.Live.Sign
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_bind fixed_pure fixed_map fixed_sample)
open Rime.Live (Play Plays Goes onGame plays_of wins_of fixed_lower)
open Rime.Live.Sign (any any_mem ev ev_mem ev_pure ev_bind ev_map ev_call ev_sample ev_each ev_ite fixed_via nd_call nd_bind nd_map nd_each nd_ite all_bind all_pure mem_bind mem_ev mem_unif mem_each scale_zero modq_zero goes_lower free)
variable {G : Setting} {T : Signer G}
structure Move (T : Signer G) where (i : Party G) (x : T.Req) (r : Option (T.Rep x)) (n : List (Note G))
abbrev Handler (T : Signer G) := (x : Ask G T.P) → x.Reply T.A
inductive Runs (st : Ctl.Step T) (ρ : Room) (v : Handler T) (g : Group G) (a : Party G → Share G) :
    (Party G → T.Link) → List (Move T) → (Party G → T.Link) → Prop
  | nil (L) : Runs st ρ v g a L [] L
  | cons {L L' l i x r k n} : (r, k, n) ∈ (fixed v (st g (a i) ρ x (L i))).support → n.length ≤ 2 →
      Runs st ρ v g a (update L i k) l L' → Runs st ρ v g a L (⟨i, x, r, n⟩ :: l) L'
def logOf : List (Move T) → List (Party G × Note G)
  | [] => []
  | m :: l => logOf l ++ m.n.map (m.i, ·)
theorem room_free (log : List (Dig × Party G × Note G)) (gid : Dig) (h₁ : log.length < G.W.qOff) (h₂ : log.length < G.W.qC)
    (h₃ : log.length < G.W.qS) : room log gid = free := by
  have u : (under log gid).length ≤ log.length := by rw [under, List.length_map]; exact List.length_filter_le _ _
  have c : #(sessionIds (under log gid)) ≤ log.length :=
    (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans u)
  simp only [room, free, Room.mk.injEq, decide_eq_true_eq]
  exact ⟨List.countP_le_length.trans_lt h₁, (List.countP_le_length.trans u).trans_lt h₂,
    funext fun ct => decide_eq_true (.inr (c.trans_lt h₃))⟩
def Wide (G : Setting) : Prop := G.W.qOff = 99 ∧ G.W.qC = 99 ∧ G.W.qS = 99

def Move.dealt (m : Move T) : (x : Dealt.Call T) × x.Reply := ⟨.request m.i (0, 0) true m.x, (m.r, m.n)⟩
structure Ready (tb : Ctl.Table T) (v : Handler T) (g : Group G) (a : Party G → Share G) (s : Dealt.State T) : Prop where
  group : s.group = some g
  shares : ∀ i, Honest i → s.shares i = some ((a i).E, 0) ∧ a i = ⟨i, s.ks i, (a i).E⟩
  answers : ∀ i x, fixed tb (Dealt.serves i 0 x) = PMF.pure (v x)
theorem Ready.request {tb : Ctl.Table T} {v g a s} (h : Ready tb v g a s) (st : Ctl.Step T) (C' : PieceSet G) {i} (hi : Honest i) (x) :
    fixed tb (Ctl.answerBy st C' (.request i (0, 0) true x) s) = (fixed v (st g (a i) (room (s.log.map (g.gid, ·)) g.gid) x
      (s.links (i, 0, 0)))).map fun r => ((r.1, r.2.2), { s with links := update s.links (i, 0, 0) r.2.1, log := r.2.2.map (i, ·) ++ s.log }) := by
  obtain ⟨e₁, e₂⟩ := h.shares i hi
  simp only [Ctl.answerBy, h.group, e₁, fixed_map, fixed_via tb (h.answers i), Bool.true_and]
  rw [← e₂]
theorem Runs.dealt {st : Ctl.Step T} {ρ} (C' : PieceSet G) {tb : Ctl.Table T} {v : Handler T} {g a L L' l}
    (h : Runs st ρ v g a L l L') (s : Dealt.State T) (hs : Ready tb v g a s) (hi : ∀ m ∈ l, Honest m.i)
    (hL : ∀ i, s.links (i, 0, 0) = L i) (hr : ∀ n, n <+: l → n ≠ l → room ((logOf n ++ s.log).map (g.gid, ·)) g.gid = ρ) :
    ∃ K, (∀ i, K (i, 0, 0) = L' i) ∧
      Goes tb (Ctl.answerBy st C') s (l.map Move.dealt) { s with links := K, log := logOf l ++ s.log } := by
  induction h generalizing s with
  | nil L => exact ⟨s.links, hL, .nil _⟩
  | @cons L L' l i x r k' n h₁ h₂ _ ih =>
    obtain ⟨K, hK, go⟩ := ih { s with links := update s.links (i, 0, 0) k', log := n.map (i, ·) ++ s.log }
      ⟨hs.group, hs.shares, hs.answers⟩ (fun m hm => hi m (List.mem_cons_of_mem _ hm))
      (fun j => by by_cases e : j = i <;> simp [e, hL]) (fun n' p q => by
        simpa only [logOf, List.append_assoc] using hr (_ :: n') ((List.prefix_cons_inj _).2 p) (by simpa using q))
    refine ⟨K, hK, .cons (s' := { s with links := update s.links (i, 0, 0) k', log := n.map (i, ·) ++ s.log }) ?_
      (by simpa only [logOf, List.append_assoc] using go)⟩
    have e := hr [] List.nil_prefix (List.cons_ne_nil _ _).symm
    simp only [logOf, List.nil_append] at e
    change _ ∈ (fixed tb (Ctl.answerBy st C' (.request i (0, 0) true x) s)).support
    rw [hs.request st C' (hi _ List.mem_cons_self), e, hL]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨(r, k', n), h₁, rfl⟩
theorem Runs.short {st : Ctl.Step T} {ρ v g a L L' l} (h : Runs st ρ v g a L l L') : ∀ n, n <+: l → (logOf n).length ≤ 2 * l.length := by
  induction h with
  | nil L => intro n p; obtain rfl := List.prefix_nil.1 p; simp [logOf]
  | cons _ h₂ _ ih =>
    rintro (_ | ⟨m, n⟩) p
    · simp [logOf]
    · obtain ⟨rfl, q⟩ := List.cons_prefix_cons.1 p
      have := ih n q; simp only [logOf, List.length_append, List.length_map, List.length_cons]; omega
theorem Wide.room (w : Wide G) (log : List (Party G × Note G)) (gid : Dig) (h : log.length < 99) :
    Mldsa87.room (log.map (gid, ·)) gid = free :=
  room_free _ _ (by rw [w.1, List.length_map]; exact h) (by rw [w.2.1, List.length_map]; exact h)
    (by rw [w.2.2, List.length_map]; exact h)
theorem Runs.dealt' (w : Wide G) {st : Ctl.Step T} (C' : PieceSet G) {tb : Ctl.Table T} {v : Handler T} {g a L L' l}
    (h : Runs st free v g a L l L') (s : Dealt.State T) (hs : Ready tb v g a s) (hi : ∀ m ∈ l, Honest m.i)
    (hL : ∀ i, s.links (i, 0, 0) = L i) (hn : s.log.length + 2 * l.length < 99) : ∃ K, (∀ i, K (i, 0, 0) = L' i) ∧
      Goes tb (Ctl.answerBy st C') s (l.map Move.dealt) { s with links := K, log := logOf l ++ s.log } :=
  h.dealt C' s hs hi hL fun n p _ => w.room _ _ (by have := h.short n p; rw [List.length_append]; omega)

def Move.whole (m : Move T) : (x : Call T) × x.Reply := ⟨.request m.i 0 m.x, m.r⟩
theorem Runs.whole (w : Wide G) (tb : (z : Ora T) → z.Ans) {v : Handler T} {g L L' l} (a : Party G → Held G)
    (h : Runs T.step free v g (fun i => (a i).toShare) L l L') (s : State T)
    (hs : ∀ m ∈ l, s.signers[m.i.val]? = some (g, a m.i) ∧ (a m.i).i = m.i)
    (hv : ∀ i x, fixed tb ((a i).answer x) = PMF.pure (v x)) (hL : ∀ i : Party G, s.links (i, 0) = L i)
    (hn : s.log.length + 2 * l.length < 99) : ∃ s', Goes tb answer s (l.map Move.whole) s' := by
  generalize ha : (fun i => (a i).toShare) = a' at h
  induction h generalizing s with
  | nil L => exact ⟨s, .nil _⟩
  | @cons L L' l i x r k' n h₁ h₂ _ ih =>
    simp only [List.length_cons] at hn
    obtain ⟨e₁, e₂⟩ := hs _ List.mem_cons_self
    obtain ⟨s', go⟩ := ih { s with links := update s.links (i, 0) k', log := n.map (g.gid, (a i).i, ·) ++ s.log }
      (fun m hm => hs m (List.mem_cons_of_mem _ hm))
      (fun j => by by_cases e : j = i <;> simp [e, hL, Fin.val_inj]) (by simp only [List.length_append, List.length_map]; omega)
    refine ⟨s', .cons ?_ go⟩
    have hr := room_free s.log g.gid (by rw [w.1]; omega) (by rw [w.2.1]; omega) (by rw [w.2.2]; omega)
    change _ ∈ (fixed tb (answer (.request i 0 x) s)).support
    simp only [answer, e₁, hr, fixed_map, fixed_via tb (hv i), hL]
    subst ha
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨(r, k', n), h₁, rfl⟩

variable {st : Ctl.Step T} {ρ : Room} {v : Handler T} {g : Group G} {a : Party G → Share G}
theorem Runs.append {L L' L'' l l'} (h : Runs st ρ v g a L l L') (h' : Runs st ρ v g a L' l' L'') : Runs st ρ v g a L (l ++ l') L'' := by
  induction h with
  | nil _ => exact h'
  | cons h₁ h₂ _ ih => exact .cons h₁ h₂ (ih h')
theorem Runs.phase (ms : List (Party G)) (n : ms.Nodup) (L k : Party G → T.Link) (x : Party G → T.Req) (r : ∀ i, Option (T.Rep (x i)))
    (o : Party G → List (Note G)) (h : ∀ i ∈ ms, (r i, k i, o i) ∈ (fixed v (st g (a i) ρ (x i) (L i))).support ∧ (o i).length ≤ 2) :
    ∃ L', Runs st ρ v g a L (ms.map fun i => ⟨i, x i, r i, o i⟩) L' ∧ (∀ i ∈ ms, L' i = k i) ∧ ∀ i ∉ ms, L' i = L i := by
  induction ms generalizing L with
  | nil => exact ⟨L, .nil L, by simp, fun _ _ => rfl⟩
  | cons i ms ih =>
    obtain ⟨hi, n⟩ := List.nodup_cons.1 n
    have ne (j) (hj : j ∈ ms) : j ≠ i := fun e => hi (e ▸ hj)
    obtain ⟨L', r', a', b'⟩ := ih n (update L i (k i)) fun j hj => by
      rw [update_of_ne (ne j hj)]; exact h j (List.mem_cons_of_mem _ hj)
    refine ⟨L', .cons (h i List.mem_cons_self).1 (h i List.mem_cons_self).2 r', fun j hj => ?_, fun j hj => ?_⟩
    · rcases List.mem_cons.1 hj with rfl | hj
      · rw [b' _ hi, update_self]
      · exact a' j hj
    · rw [List.mem_cons, not_or] at hj; rw [b' j hj.2, update_of_ne hj.1]
end Rime.Mldsa87.Live.Sign
