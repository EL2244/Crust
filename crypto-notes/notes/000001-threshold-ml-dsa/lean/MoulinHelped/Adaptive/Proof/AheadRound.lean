import MoulinHelped.Adaptive.Proof.AheadRules
/-! # Late draws against one draw for each session: the streams, the message and the mask of a round of four -/
open Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open MoulinMajority.Check (back back_lt avg_swap avg_congr_on Post.avg_map')
open scoped ENNReal
variable {G : Setup} {β γ' : Type} (g : Oracles)

/-- A condition on notes, on the distribution of the draws and on the numbers of committed sessions. -/
abbrev NoteCond (G : Setup) := Notes G → PMF (AllDraws G) → (ℕ → ℕ) → Prop
/-- The program p on late draws gives at most what p' gives on average. -/
def SimLeads (pre : NoteCond G) (p p' : Sims G β) (post : β → NoteCond G) : Prop :=
  ∀ n l ν κ, pre n ν κ → ∀ F F' : (β × Notes G) × List KeyState → ℝ≥0∞,
    (∀ b n l ν κ, post b n ν κ → F ((b, n), l) ≤ avg ν fun c => F' ((b, n.recast c κ), l)) →
    avg (onBox G g (p n) l) F ≤ avg ν fun c => avg (onBox G g (p' (n.recast c κ)) l) F'
variable {g} {pre : NoteCond G} {post : β → NoteCond G}
theorem LateLeads.sim {pre : DrawCond G} {post : β → DrawCond G} {p p' : StateT (State G) (Sims G) β} (h : LateLeads g pre p p' post) (s : State G) :
    SimLeads g (pre s) (p s) (p' s) fun r => post r.1 r.2 := fun n l ν κ e F F' H => h s n l ν κ e F F' fun b s n l ν κ z => H (b, s) n l ν κ z
theorem SimLeads.bind {p p' : Sims G γ'} {f f' : γ' → Sims G β} {mid : γ' → NoteCond G}
    (hp : SimLeads g pre p p' mid) (hf : ∀ b, SimLeads g (mid b) (f b) (f' b) post) : SimLeads g pre (p >>= f) (p' >>= f') post := by
  intro n l ν κ h F F' H
  simp only [@ahead_sims_bind G _ _ g ⟨fun _ => False⟩, ahead_bind]
  exact hp n l ν κ h _ _ fun b n l ν κ hb => hf b n l ν κ hb F F' H
theorem SimLeads.pure {b : β} (h : ∀ n ν κ, pre n ν κ → post b n ν κ) : SimLeads g pre (pure b) (pure b) post := by
  intro n l ν κ e F F' H
  have z (n F) : avg (onBox G g ((Pure.pure b : Sims G β) n) l) F = F ((b, n), l) := avg_pure ..
  simp only [z]
  exact H b n l ν κ (h n ν κ e)
theorem SimLeads.map {p p' : Sims G γ'} (f : γ' → β) (h : SimLeads g pre p p' fun b => post (f b)) : SimLeads g pre (f <$> p) (f <$> p') post := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact h.bind fun _ => .pure fun _ _ _ => id
theorem SimLeads.mono {pre' : NoteCond G} {post' : β → NoteCond G} {p p' : Sims G β} (h : SimLeads g pre' p p' post')
    (e : ∀ n ν κ, pre n ν κ → pre' n ν κ) (e' : ∀ b n ν κ, post' b n ν κ → post b n ν κ) : SimLeads g pre p p' post :=
  fun n l ν κ z F F' H => h n l ν κ (e n ν κ z) F F' fun b n l ν κ q => H b n l ν κ (e' b n ν κ q)
theorem SimLeads.given {p p' : Sims G β} {P : Prop} (e : ∀ n ν κ, pre n ν κ → P) (h : P → SimLeads g pre p p' post) : SimLeads g pre p p' post :=
  fun n l ν κ z => h (e n ν κ z) n l ν κ z

theorem PartRedrawn.eq {ν : PMF (AllDraws G)} {k : ℕ} {p : DrawPart G} (h : PartRedrawn ν k p) (lt : ∀ c ∈ ν.support, k < c.1.length)
    {Ψ : AllDraws G → ℝ≥0∞} (Ψ' : Coins G → AllDraws G → ℝ≥0∞) (e : ∀ u c ω, c.1[k]? = some ω → Ψ (p.put k u c) = Ψ' u c) :
    avg ν Ψ = avg (coinLaw G) fun u => avg ν (Ψ' u) := by
  rw [h Ψ]
  refine ahead_congr fun u => (ahead_map ..).trans (avg_congr_on fun c hc => e u c (c.1[k]'(lt c hc)) (by simp [lt c hc]))
/-- Draws that are all 0. -/
def Coins.blank (G : Setup) : Coins G := ⟨0, 0, 0, 0, 0, 0, 0⟩
/-- The place of the next round of run a among the draws of its session. -/
def OnlineRun.cell (a : OnlineRun G) : Party G × Fin 32 × Fin 4 := (a.party, a.place.1, a.place.2)
theorem ahead_spend {a : OnlineRun G} {n : Notes G} {κ : ℕ → ℕ} {c : AllDraws G} {y : Moved G} {ω : Coins G} (hy : n.moved[a.own.1]? = some y)
    (hc : c.1[κ y.k]? = some ω) (p : DrawPart G) (k) (e : ∀ ω : Coins G, p.take (.blank G) ω =
      { ω with round := fun j τ r => if (j, τ, r) = a.cell then k (ω.round j τ r) else ω.round j τ r }) :
    Sim.spend a k (n.recast c κ) = pure (ω.at a.cell, n.recast (p.put (κ y.k) (.blank G) c) κ) := by
  have y' : (n.recast c κ).moved[a.own.1]? = some { y with k := κ y.k } := by simp [Notes.recast, hy]
  have c' : (n.recast c κ).coins[κ y.k]? = some ω := hc
  simp only [Sim.spend, y', c', Option.bind_some, Option.map_some, Option.elim]
  congr 2
  simp only [Notes.recast, DrawPart.put, List.modify_eq_set_getElem?, hc, Option.map_eq_map, Option.map_some, Option.getD_some, e]
  congr 3
  funext j τ r
  by_cases h : (j, τ, r) = a.cell
  · rw [if_pos h]
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [update_self]
  · rw [if_neg h]
    by_cases h₁ : j = a.party
    · subst h₁
      rw [update_self]
      by_cases h₂ : τ = a.place.1
      · subst h₂
        rw [update_self, update_of_ne fun z => h (by rw [z]; rfl)]
      · rw [update_of_ne h₂]
    · rw [update_of_ne h₁]
theorem DrawPart.put_blank {p : DrawPart G} {k : ℕ} (e : ∀ u ω, p.take (.blank G) (p.take u ω) = p.take (.blank G) ω) (u : Coins G) (c : AllDraws G) :
    p.put k (.blank G) (p.put k u c) = p.put k (.blank G) c := by
  unfold DrawPart.put
  rw [List.modify_modify_eq]
  exact congrArg (fun f => (c.1.modify k f, c.2)) (funext (e u))

variable (F D : Finset (Party G)) {w : World G} {I : SessionId G} {k : ℕ} {γ : Traces G} {a : OnlineRun G} {M : List (Party G × Transcript G)} {y₀}
theorem LateCore.record {n ν κ} (h : LateCore γ w M n ν κ) {no : ℕ} (hy : w.committed[no]? = some (I, y₀)) (hk : back w.tables I = some k) :
    ∃ y, n.moved[no]? = some y ∧ κ y.k = k := by
  obtain ⟨l1, -⟩ := h.link _ _ hy
  have lt : no < w.committed.length := (List.getElem?_eq_some_iff.1 hy).1
  obtain ⟨y, y1, y2⟩ : ∃ y, n.moved[no]? = some y ∧ y.k = no := by
    have := congrArg (·[no]?) h.ks
    simpa [lt] using this
  exact ⟨y, y1, y2 ▸ Option.some.inj (l1.symm.trans hk)⟩
theorem late_leads_fresh (hy : w.committed[a.own.1]? = some (I, y₀)) (hk : back w.tables I = some k) (old : w.HasRead γ.R I (.link a.cell)) :
    SimLeads g (fun n ν κ => LateCore γ w M n ν κ ∧ PartRedrawn ν k (.link a.cell) ∧ PartRedrawn ν k (.word a.cell))
      ((Sim.lateRounds F D).fresh a) ((Sim.roundsAt F D).fresh a)
      fun _ n ν κ => LateCore { γ with links := γ.links ++ [a.transcript] } w M n ν κ ∧ PartRedrawn ν k (.word a.cell) := by
  intro n l ν κ ⟨h, hl, hw⟩ Φ Φ' H
  let _ : Bad := ⟨fun _ => False⟩
  obtain ⟨y, y1, rfl⟩ := h.record hy hk
  have e : avg (onBox G g ((Sim.lateRounds F D).fresh a n) l) Φ = avg (unif (Table G)) fun T => Φ ((T, n), l) := by
    show avg (onBox G g (_ <$> sample _) l) Φ = _
    rw [onBox_map, onBox_sample, Post.avg_map', Post.avg_map']
  let z := (DrawPart.link a.cell).put (κ y.k) (.blank G)
  have e' (c : AllDraws G) (ω : Coins G) (hc : c.1[κ y.k]? = some ω) : avg (onBox G g ((Sim.roundsAt F D).fresh a (n.recast c κ)) l) Φ' =
      Φ' (((ω.at a.cell).1, n.recast ((z c).mask a.transcript (ω.at a.cell).2.2) κ), l) := by
    simp only [Sim.roundsAt]
    rw [ahead_sims_bind, ahead_spend y1 hc (.link a.cell) _ fun _ => rfl, onBox_pure, PMF.pure_bind]
    exact avg_pure ..
  rw [e, hl.eq (fun c hc => h.len c hc ▸ back_lt hk)
    (fun u c => Φ' (((u.at a.cell).1, n.recast ((z c).mask a.transcript (u.at a.cell).2.2) κ), l)) fun u c ω hc => ?_,
    ← ahead_link a.cell fun v => avg ν fun c => Φ' ((v.1, n.recast ((z c).mask a.transcript v.2) κ), l), ahead_prod]
  · refine avg_le_avg fun T _ => (H T n l _ κ ⟨(h.read hk old nofun (.blank G)).linked a.transcript,
      (hw.put (p' := .link a.cell) (fun q => nomatch q.2) (.blank G)).maskGrown a.transcript⟩).trans_eq ?_
    simp only [maskGrown, ahead_bind, ahead_map, z]
  · rw [e' _ ((DrawPart.link a.cell).take u ω) (by simp [DrawPart.put, hc])]
    simp only [z]
    rw [DrawPart.put_blank fun u ω => ?_]
    · simp only [DrawPart.take, Coins.at, RoundDraws.link, if_true]
    · simp only [DrawPart.take]
      congr 1
      funext j τ r
      simp only [RoundDraws.link]
      split_ifs <;> rfl
section
variable [Bad] {f : Outgoing G OutputShares} {x : Vals} {s : State G}
/-- The message of a signer that counts as honest. -/
theorem late_leads_say (hC : γ.C = G.corrupt) (hd : a.transcript ∈ γ.links) (seat : a.party ∈ a.transcript.task.signers \ G.corrupt)
    (new : (a.party, a.transcript) ∉ s.fast.marks.map (·.1)) (u : Vals) {n l ν κ} (h : LateCore γ w (s.fast.marks.map (·.1)) n ν κ)
    (Φ Φ' : ((Vals × State G) × Notes G) × List KeyState → ℝ≥0∞)
    (H : ∀ y n l ν κ, LateCore γ w ((a.party, a.transcript) :: s.fast.marks.map (·.1)) n ν κ →
      Φ ((s.formed a f y, n), l) ≤ avg ν fun c => Φ' ((s.formed a f y, n.recast c κ), l)) :
    avg (unif OneStream) (fun m => avg (onBox G g (Sim.say u a f x s { n with masks := update n.masks a.transcript (nth m) }) l) Φ) ≤
      avg ν fun c => avg (onBox G g (Sim.say u a f x s (n.recast c κ)) l) Φ' := by
  have up := h.marks (List.subset_cons_self (a.party, a.transcript) _)
  by_cases last : s.Last a
  · rw [h.masks _ hd (fun z => new (z _ (hC ▸ seat)))]
    refine avg_le_avg fun m _ => ?_
    let n' : Notes G := { n with masks := update n.masks a.transcript (nth m) }
    have e (c) (hc : c ∈ (ν.map (AllDraws.mask a.transcript m)).support) : avg (onBox G g (Sim.say u a f x s (n.recast c κ)) l) Φ' =
        avg (onBox G g (Sim.close a f s n') l) fun r =>
          let y := r.1.1 - ∑ i ∈ (a.transcript.task.signers \ G.corrupt).erase a.party, r.1.2.sent a.transcript i
          Φ' ((s.formed a f (y + x), (r.1.2.said a y).recast c κ), r.2) := by
      obtain ⟨c₀, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
      rw [show n.recast (c₀.mask a.transcript m) κ = n'.recast (c₀.mask a.transcript m) κ from rfl, say_last g last,
        (recast_close g a f s n' l).1 _ κ (by simp only [AllDraws.mask, n', update_self]), Post.avg_map', Post.avg_map']
      rfl
    rw [avg_congr_on e, avg_swap, say_last g last, Post.avg_map']
    refine avg_le_avg fun r hr => H _ _ _ _ κ ((up.shut (fun j hj => ?_) m).alike ((recast_close g a f s n' l).2 r hr))
    by_cases q : j = a.party
    · exact q ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (last j (mem_erase.2 ⟨q, hC ▸ hj⟩))
  · simp only [say_early g last, avg_pure]
    refine (avg_le_avg fun m _ => ?_).trans (avg_const (unif OneStream) _).le
    exact H (u + x) (Notes.said { n with masks := update n.masks a.transcript (nth m) } a u) l ν κ (up.alike ⟨rfl, rfl⟩)
end
variable {f : Outgoing G OutputShares} {x : Vals} {s : State G}
theorem late_leads_pad (hC : γ.C = D) (hy : w.committed[a.own.1]? = some (I, y₀)) (hk : back w.tables I = some k) (old : w.HasRead γ.R I (.word a.cell))
    (hd : a.transcript ∈ γ.links) (seat : a.party ∈ a.transcript.task.signers) (new : (a.party, a.transcript) ∉ s.fast.marks.map (·.1)) (π : Table G) :
    SimLeads g (fun n ν κ => LateCore γ w (s.fast.marks.map (·.1)) n ν κ ∧ PartRedrawn ν k (.word a.cell))
      ((Sim.lateRounds F D).pad π a f x s) ((Sim.roundsAt F D).pad π a f x s)
      fun b n ν κ => b.2.runs = s.runs ∧ b.2.fast.waits = s.fast.waits ∧ b.2.fast.marks.map (·.1) = (a.party, a.transcript) :: s.fast.marks.map (·.1) ∧
        LateCore γ w (b.2.fast.marks.map (·.1)) n ν κ := by
  intro n l ν κ ⟨h, hw⟩ Φ Φ' H
  let _ : Bad := Bad.of D
  obtain ⟨y, y1, rfl⟩ := h.record hy hk
  let z := (DrawPart.word a.cell).put (κ y.k) (.blank G)
  have e' (c : AllDraws G) (ω : Coins G) (hc : c.1[κ y.k]? = some ω) : onBox G g ((Sim.roundsAt F D).pad π a f x s (n.recast c κ)) l =
      onBox G g (Sim.roundAt F D (nth (ω.at a.cell).2.1) π a f x s (n.recast (z c) κ)) l := by
    simp only [Sim.roundsAt]
    rw [ahead_sims_bind, ahead_spend y1 hc (.word a.cell) _ fun _ => rfl, onBox_pure, PMF.pure_bind]
  have h₀ := h.read hk old nofun (.blank G)
  rw [hw.eq (fun c hc => h.len c hc ▸ back_lt hk)
    (fun u c => avg (onBox G g (Sim.roundAt F D (nth (u.at a.cell).2.1) π a f x s (n.recast (z c) κ)) l) Φ') fun u c ω hc => ?_,
    ← ahead_word a.cell fun v => avg ν fun c => avg (onBox G g (Sim.roundAt F D (nth v) π a f x s (n.recast (z c) κ)) l) Φ']
  · have back (v : OneStream) := ahead_map ν z fun c => avg (onBox G g (Sim.roundAt F D (nth v) π a f x s (n.recast c κ)) l) Φ'
    simp only [← back]
    by_cases q : a.party ∈ D
    · have one (u n F') : avg (onBox G g (Sim.roundAt F D u π a f x s n) l) F' = F' ((@State.roundOn G (Bad.of F) π a f x s, n), l) := by
        rw [Sim.roundAt, if_pos q]; exact avg_pure ..
      simp only [one, avg_const, Sim.lateRounds, if_pos q, pure_bind]
      exact H _ n l _ κ ⟨rfl, rfl, rfl, h₀.marks (List.subset_cons_self ..)⟩
    · have mem (j) : j ∈ G.corrupt ↔ j ∈ D := by
        simp only [Setup.corrupt, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨i, hi, e⟩ => Fin.ext e ▸ hi, fun hj => ⟨j, hj, rfl⟩⟩
      simp only [Sim.lateRounds, Sim.roundAt, if_neg q]
      rw [ahead_sims_bind, ahead_bind, Sim.drawLate, onBox_map, onBox_sample, Post.avg_map', Post.avg_map', ahead_prod]
      refine avg_le_avg fun u _ => ?_
      dsimp only
      have := late_leads_say (g := g) (f := f) (x := x + padAmong π (insert a.party ((a.transcript.task.signers ∩ D) \ F)) a.party) (l := l)
        (hC.trans (Finset.ext mem).symm) hd (mem_sdiff.2 ⟨seat, fun e => q ((mem _).1 e)⟩) new (nth u) h₀ Φ Φ'
        fun y n l ν κ h => H _ n l ν κ ⟨rfl, rfl, rfl, h⟩
      exact this
  · rw [e' _ ((DrawPart.word a.cell).take u ω) (by simp [DrawPart.put, hc])]
    simp only [z]
    rw [DrawPart.put_blank fun u ω => ?_]
    · simp only [DrawPart.take, Coins.at, RoundDraws.word, if_true]
    · simp only [DrawPart.take]
      congr 1
      funext j τ r
      simp only [RoundDraws.word]
      split_ifs <;> rfl
variable {c : ℕ} (ℓ : List (Transcript G × Table G))
/-- One round at one signer. -/
theorem late_leads_hook (hC : γ.C = D) (hl : γ.links = ℓ.map (·.1)) {k} (fly : UnspentAloft γ.R w s c a (.send f k)) :
    SimLeads g (LateCore γ w (s.fast.marks.map (·.1))) (((Sim.lateRounds F D).hooks (Sim.hooksAt D)).pad a f x s ℓ)
      (((Sim.roundsAt F D).hooks (Sim.hooksAt D)).pad a f x s ℓ)
      fun b n ν κ => b.1.2.runs = s.runs ∧ b.1.2.fast.waits = s.fast.waits ∧
        (∀ y ∈ b.1.2.fast.marks.map (·.1), y ∈ s.fast.marks.map (·.1) ∨ y = (a.party, a.transcript)) ∧
        LateCore ⟨γ.C, b.2.map (·.1), insert a.spot γ.R⟩ w (b.1.2.fast.marks.map (·.1)) n ν κ := by
  refine SimLeads.given (P := w.Nonced ∧ (w.committed.map (·.1)).Nodup) (fun _ _ _ h => ⟨h.fair, h.nodup⟩) fun ⟨fair, nodup⟩ => ?_
  obtain ⟨free, lt, lt', seat, new⟩ := fly.new fair nodup
  obtain ⟨b, hb, -, -, -, ⟨I, y₀⟩, hy, hI⟩ := fly.unspent.ticket a (List.mem_of_getElem? fly.get)
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hb
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 fun z => MoulinMajority.Check.back_none.1 z ((fair i b hi).3 I hI)
  have cell : (a.own.1, a.cell.1, a.cell.2.1.val, a.cell.2.2.val) = a.spot := by
    simp only [OnlineRun.cell, OnlineRun.place, OnlineRun.spot, Fin.val_ofNat, Nat.mod_eq_of_lt lt']
    rw [Nat.mod_eq_of_lt (by exact lt)]; rfl
  have old : ∃ no y, w.committed[no]? = some y ∧ y.1 = I ∧ (no, a.cell.1, a.cell.2.1.val, a.cell.2.2.val) ∈ insert a.spot γ.R :=
    ⟨_, _, hy, rfl, cell ▸ Set.mem_insert ..⟩
  have unread : ¬ ∃ no y, w.committed[no]? = some y ∧ y.1 = I ∧ (no, a.cell.1, a.cell.2.1.val, a.cell.2.2.val) ∈ γ.R := by
    rintro ⟨no, y, h₁, rfl, h₂⟩
    obtain rfl : no = a.own.1 := (List.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.1 h₁).1) nodup).1 (by simp [h₁, hy])
    exact free (cell ▸ h₂)
  refine SimLeads.bind (mid := fun y n ν κ => a.transcript ∈ y.2.map (·.1) ∧
    LateCore ⟨γ.C, y.2.map (·.1), insert a.spot γ.R⟩ w (s.fast.marks.map (·.1)) n ν κ ∧ PartRedrawn ν k (.word a.cell)) ?_ fun ⟨π, ℓ'⟩ => ?_
  · rcases e : ℓ.lookup a.transcript with _ | π
    · refine SimLeads.map _ ((late_leads_fresh F D (γ := ⟨γ.C, ℓ.map (·.1), insert a.spot γ.R⟩) hy hk old).mono
        (fun _ _ _ h => ⟨h.more rfl (hl ▸ List.Subset.refl _) (Set.subset_insert ..), h.fresh I k _ hk unread, h.fresh I k _ hk unread⟩)
        fun _ _ _ _ h => ⟨by simp, by simpa only [List.map_append, List.map_cons, List.map_nil] using h.1, h.2⟩)
    · exact .pure fun _ _ _ h => ⟨(ahead_lookup _ _).1 (by rw [e]; rfl), h.more rfl (hl ▸ List.Subset.refl _) (Set.subset_insert ..),
        h.fresh I k _ hk unread⟩
  · refine SimLeads.given (fun _ _ _ h => h.1) fun hd => ?_
    dsimp only
    split_ifs
    · exact SimLeads.map _ ((late_leads_pad F D (γ := ⟨γ.C, ℓ'.map (·.1), insert a.spot γ.R⟩) hC hy hk old hd seat new π).mono (fun _ _ _ h => h.2)
        fun _ _ _ _ h => ⟨h.1, h.2.1, fun y hy => (List.mem_cons.1 (h.2.2.1 ▸ hy)).symm, h.2.2.2⟩)
    · exact .pure fun _ _ _ h => ⟨rfl, rfl, fun _ => .inl, h.2.1⟩
/-- The relation after a move, where ℓ lists the streams for pads. -/
def LateAfter (C : Finset (Party G)) (w : World G) (s : State G) (ℓ : List (Transcript G × Table G)) : NoteCond G :=
  fun n ν κ => ∃ R, LateUnread ⟨C, ℓ.map (·.1), R⟩ w s n ν κ
variable [Bad]
theorem late_leads_brief {R} (p : PostCommit G Unit) : ∀ s : State G, UnspentAloft R w s c a p →
    SimLeads g (LateCore ⟨D, ℓ.map (·.1), R⟩ w (s.fast.marks.map (·.1)))
      (State.fastSettle ((Sim.lateRounds F D).hooks (Sim.hooksAt D)) c x p s ℓ)
      (State.fastSettle ((Sim.roundsAt F D).hooks (Sim.hooksAt D)) c x p s ℓ) fun b => LateAfter D w b.1.2 b.2 := by
  induction p with
  | done _ => exact fun s fly => .pure fun _ _ _ h => ⟨R, h, fly.unspent⟩
  | fail => exact fun s fly => .pure fun _ _ _ h => ⟨R, h, fly.unspent⟩
  | send f k _ =>
    intro s fly
    have e (ρ : Rounds G (Sims G)) : State.fastSettle (ρ.hooks (Sim.hooksAt D)) c x (.send f k) s ℓ =
        (fun r => (r.1.2.flew c a f k r.1.1, r.2)) <$> (ρ.hooks (Sim.hooksAt D)).pad a f x s ℓ := by
      simp only [State.fastSettle, fly.get, Option.elim]
      rw [map_eq_pure_bind (m := Sims G)]
      rfl
    rw [e, e]
    exact SimLeads.map _ ((late_leads_hook F D ℓ (γ := ⟨D, ℓ.map (·.1), R⟩) rfl rfl fly).mono (fun _ _ _ => id)
      fun _ _ _ _ h => ⟨_, h.2.2.2, fly.land h.1 h.2.1 h.2.2.1 _⟩)
  | ask z k ih =>
    intro s fly
    have e (ρ : Rounds G (Sims G)) (n l) : onBox G g (State.fastSettle (ρ.hooks (Sim.hooksAt D)) c x (.ask z k) s ℓ n) l =
        onBox G g (State.fastSettle (ρ.hooks (Sim.hooksAt D)) c x (k (z.ans g)) (s.did g a z) ℓ n) l := by
      simp only [State.fastSettle, fly.get, Option.elim]
      show onBox G g ((((·, ℓ) <$> (Sim.hooksAt D).lift (s.serve a z) : Sims G _) >>= fun r =>
        State.fastSettle (ρ.hooks (Sim.hooksAt D)) c x (k r.1.1) r.1.2 r.2) n) l = _
      rw [bind_map_left, ahead_sims_bind]
      simp only [Sim.hooksAt, onBox_map, onBox_boxed, fixed_serve, PMF.pure_map, PMF.pure_bind]
    intro n l ν κ h Φ Φ' H
    simp only [e]
    exact ih _ _ (fly.ask (g := g)) n l ν κ (by cases z <;> exact h) Φ Φ' H
end MoulinHelped.Adaptive
