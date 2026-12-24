import MoulinHelped.Witness.Packed.View
import MoulinHelped.Witness.PackedControls.GameCoverHub
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Cover
open Classical Finset Function Shared.Games Moulin.Proof Common

section MapAt
variable {G : Setup} {O Q : Type} {R : Q → Type} {β : Type} (f : Outgoing G O → Outgoing G O)
def mapAt : ℕ → PartySteps G O Q R β → PartySteps G O Q R β
  | 0, .send m k => .send (f m) k
  | n + 1, .send m k => .send m fun r l => mapAt n (k r l)
  | _, .done b => .done b
  | _, .fail => .fail
  | _, .ask x k => .ask x k

theorem mapAt_done (n : ℕ) (b : β) : mapAt f n (.done b : PartySteps G O Q R β) = .done b := by cases n <;> rfl
theorem mapAt_fail (n : ℕ) : mapAt f n (.fail : PartySteps G O Q R β) = .fail := by cases n <;> rfl
theorem mapAt_ask (n : ℕ) (x : Q) (k : R x → PartySteps G O Q R β) : mapAt f n (.ask x k) = .ask x k := by cases n <;> rfl
theorem after_done (l : List (Got G)) (b : β) : (PartySteps.done b : PartySteps G O Q R β).after l = .done b := by cases l <;> rfl
theorem after_ask (l : List (Got G)) (x : Q) (k : R x → PartySteps G O Q R β) : (PartySteps.ask x k).after l = .ask x k := by
  cases l <;> rfl

theorem mapAt_after_le : ∀ (l : List (Got G)) (n : ℕ) (p : PartySteps G O Q R β), l.length ≤ n →
    (mapAt f n p).after l = mapAt f (n - l.length) (p.after l)
  | [], n, p, _ => by rw [PartySteps.after_nil, PartySteps.after_nil]; rfl
  | r :: l, n, p, h => by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at h; omega⟩
    cases p with
    | send m k =>
      rw [mapAt, PartySteps.after_fly_cons, PartySteps.after_fly_cons, List.length_cons, Nat.add_sub_add_right]
      exact mapAt_after_le l n _ (by simp at h; omega)
    | done b => simp only [mapAt_done, after_done]
    | fail => simp only [mapAt_fail, PartySteps.after_fail]
    | ask x k => simp only [mapAt_ask, after_ask]

theorem mapAt_after_gt : ∀ (l : List (Got G)) (n : ℕ) (p : PartySteps G O Q R β), n < l.length → (mapAt f n p).after l = p.after l
  | [], n, p, h => absurd h (by simp)
  | r :: l, 0, p, _ => by cases p <;> rfl
  | r :: l, n + 1, p, h => by
    cases p with
    | send m k =>
      rw [mapAt, PartySteps.after_fly_cons, PartySteps.after_fly_cons]
      exact mapAt_after_gt l n _ (by simp at h; omega)
    | done b => rfl
    | fail => rfl
    | ask x k => rfl

theorem mapAt_sent : ∀ (l : List (Got G)) (n : ℕ) (p : PartySteps G O Q R β),
    (mapAt f n p).sent l = (p.sent l).mapIdx fun e s => if e = n then f s else s
  | [], 0, p => by cases p <;> rfl
  | [], n + 1, p => by cases p <;> simp [mapAt, PartySteps.sent]
  | r :: l, 0, p => by
    cases p with
    | send m k =>
      simp only [mapAt, PartySteps.sent, List.mapIdx_cons, if_pos rfl]
      congr 1
      refine List.ext_getElem (by simp) fun e h1 h2 => ?_
      simp
    | done b => rfl
    | fail => rfl
    | ask x k => rfl
  | r :: l, n + 1, p => by
    cases p with
    | send m k =>
      simp only [mapAt, PartySteps.sent, List.mapIdx_cons, if_neg (Nat.succ_ne_zero n).symm, mapAt_sent l n, Nat.add_right_cancel_iff]
    | done b => rfl
    | fail => rfl
    | ask x k => rfl
end MapAt

section Member
variable {G : Setup} (t : Task G) (i : Party G)
def bareF (m : Outgoing G (PartyState G)) : Outgoing G (PartyState G) :=
  { m with body := fun o => { m.body o with covered := showingC t i false {} 3 (showsAt t {} 3) o } }

theorem memberG_mapAt (hk : t.slots ≠ 0) (P : Plan) : memberG true false P t i = mapAt (bareF t i) 2 (P.party t i) := by
  simp only [memberG, Plan.party, if_pos hk]
  rfl

theorem bareF_three (γ : ℕ → Broadcast G) : bareF t i (sentAt t γ i 3) = bareSent t γ i 3 := rfl
theorem bareSent_ne (γ : ℕ → Broadcast G) {n : ℕ} (h : n ≠ 3) : bareSent t γ i n = sentAt t γ i n := if_neg h
theorem bareSent_three (γ : ℕ → Broadcast G) : bareSent t γ i 3 =
    { echo := echo t i, body := fun o => { covered := showingC t i false {} 3 (showsAt t {} 3) o, toCoordinator := t.plan.roundingMessage t i o } } :=
  if_pos rfl

theorem mapIdx_bare (γ : ℕ → Broadcast G) (m : ℕ) :
    ((List.range' 1 m).map (sentAt t γ i)).mapIdx (fun e s => if e = 2 then bareF t i s else s) =
      (List.range' 1 m).map (bareSent t γ i) := by
  refine List.ext_getElem (by simp) fun e h1 h2 => ?_
  simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_range']
  split_ifs with he
  · subst he; exact bareF_three t i γ
  · exact (bareSent_ne t i γ (by omega)).symm
end Member

theorem stagesCov : ∀ (G : Setup) (t : Task G), Ok t → ∀ (P : Plan) (i : Party G) (d : Transcript G), d.task = t →
    let n := d.past.length; let p := memberG true false P t i
    (n < 18 → Goes t d.reply n → (∃ k, p.after d.gots = .send (bareSent t d.reply i (n + 1)) k) ∧
      p.sent d.gots = (List.range' 1 (n + 1)).map (bareSent t d.reply i)) ∧
    (18 ≤ n → Goes t d.reply 17 → p.after d.gots = (if i ∈ t.holders then .done (ended t d.reply) else .fail) ∧
      p.sent d.gots = (List.range' 1 18).map (bareSent t d.reply i)) ∧
    (¬ Goes t d.reply (min n 17) → p.after d.gots = .fail) := by
  intro G t ok P i d hd
  obtain ⟨s1, s2, s3⟩ := stages G t ok P i d hd
  have hlen : d.gots.length = d.past.length := by simp [Transcript.gots]
  rw [memberG_mapAt t i ok.packed P]
  dsimp only at s1 s2 s3 ⊢
  refine ⟨fun h go => ?_, fun h go => ?_, fun go => ?_⟩
  · obtain ⟨⟨k, hk⟩, hs⟩ := s1 h go
    refine ⟨?_, by rw [mapAt_sent, hs, mapIdx_bare]⟩
    by_cases h2 : d.past.length ≤ 2
    · rw [mapAt_after_le _ d.gots 2 _ (by omega), hk, hlen]
      rcases Nat.lt_or_ge d.past.length 2 with e | e
      · obtain ⟨m, hm⟩ : ∃ m, 2 - d.past.length = m + 1 := ⟨1 - d.past.length, by omega⟩
        rw [hm, mapAt, bareSent_ne _ _ _ (by omega)]
        exact ⟨_, rfl⟩
      · obtain e : d.past.length = 2 := by omega
        rw [e]
        exact ⟨k, rfl⟩
    · rw [mapAt_after_gt _ d.gots 2 _ (by omega), hk, bareSent_ne _ _ _ (by omega)]
      exact ⟨k, rfl⟩
  · obtain ⟨ha, hs⟩ := s2 h go
    exact ⟨by rw [mapAt_after_gt _ d.gots 2 _ (by omega), ha], by rw [mapAt_sent, hs, mapIdx_bare]⟩
  · have hf := s3 go
    by_cases h2 : d.past.length ≤ 2
    · rw [mapAt_after_le _ d.gots 2 _ (by omega), hf, mapAt_fail]
    · rw [mapAt_after_gt _ d.gots 2 _ (by omega), hf]

theorem shapeCov {G : Setup} (t : Task G) (γ : ℕ → Broadcast G) (i : Party G) (n : ℕ) :
    (bareSent t γ i n).echo = (sentAt t γ i n).echo ∧ (bareSent t γ i n).lists = (sentAt t γ i n).lists ∧
      (bareSent t γ i n).spread = (sentAt t γ i n).spread ∧ (bareSent t γ i n).step = (sentAt t γ i n).step := by
  by_cases h : n = 3
  · subst h; rw [bareSent_three, sentAt_three]; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [bareSent_ne t i γ h]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem congrCov {G : Setup} (t : Task G) (γ γ' : ℕ → Broadcast G) (i : Party G) (n : ℕ) (h : ∀ e < n, γ e = γ' e) :
    bareSent t γ i n = bareSent t γ' i n := by
  by_cases h3 : n = 3
  · subst h3; rw [bareSent_three, bareSent_three]
  · rw [bareSent_ne t i γ h3, bareSent_ne t i γ' h3]; exact sentAt_congr i h

theorem showsAt_three {G : Setup} (t : Task G) (r : Broadcast G) :
    showsAt t r 3 = (List.range (Packed.roots t)).map fun n => (⟨[(plainValue t n, plainValue t n)], 0, 0⟩ : SlotRelation) := if_pos rfl

theorem showingC_sight {G : Setup} {t : Task G} {i : Party G} {o o' : PartyState G} {n : ℕ}
    (pts : ∀ b x, x < place t b n → points t i o b x = points t i o' b x) (r : Broadcast G) {l : List SlotRelation}
    (h : ∀ x ∈ l, Plain t (place t false n) x.l ∧ ∀ p ∈ x.pairs, Plain t (place t false n) p.1 ∧ Plain t (place t false n) p.2) :
    showingC t i false r n l o = showingC t i false r n l o' := by
  unfold showingC
  refine congrArg MoulinMajority.ofP (funext fun j => ?_)
  cases e : l[j]? with
  | none => simp only [Option.elim]
  | some x =>
    obtain ⟨h1, h2⟩ := h x (List.mem_of_getElem? e)
    simp only [Option.elim, Bool.false_eq_true, if_false, sub_zero]
    exact Frame.onPoints_sight (Frame.plain_sight pts h1) fun p m => ⟨Frame.plain_sight pts (h2 p m).1, Frame.plain_sight pts (h2 p m).2⟩

theorem squares_plain {G : Setup} (t : Task G) : ∀ x ∈ showsAt t {} 3, Plain t (place t false 3) x.l ∧
    ∀ p ∈ x.pairs, Plain t (place t false 3) p.1 ∧ Plain t (place t false 3) p.2 := by
  intro x hx
  rw [showsAt_three] at hx
  obtain ⟨e', he, rfl⟩ := List.mem_map.1 hx
  have lt : rest t false + e' < top t false := by
    rw [top_false, start_11]; have := List.mem_range.1 he; unfold Packed.roots at this; omega
  have p : Plain t (place t false 3) (plainValue t e') := fun v v' h =>
    h _ (by rw [place_three]; unfold top at lt; simp at lt; omega) (.inl lt)
  exact ⟨fun _ _ _ => rfl, fun q hq => by rw [List.mem_singleton.1 hq]; exact ⟨p, p⟩⟩

theorem causalCov : ∀ (G : Setup) (t : Task G), Ok t → ∀ γ i n (o o' : PartyState G), Goes t γ (n - 1) → o.streams = o'.streams →
    (3 ≤ n → o.dither = o'.dither) → (∀ b x, x < place t b n → o.received b i x = o'.received b i x) →
    (bareSent t γ i n).body o = (bareSent t γ i n).body o' := by
  intro G t ok γ i n o o' go hk hd hh
  by_cases h3 : n = 3
  · subst h3
    have pts (b x) (hx : x < place t b 3) : points t i o b x = points t i o' b x := points_congr hk (hh b x hx)
    rw [bareSent_three]
    show ({ covered := showingC t i false {} 3 (showsAt t {} 3) o, toCoordinator := t.plan.roundingMessage t i o } : Message G) = { covered := _, toCoordinator := _ }
    rw [Frame.field_sight ok pts hk (hd le_rfl) le_rfl, showingC_sight pts {} (squares_plain t)]
  · rw [bareSent_ne t i γ h3]; exact causal G t ok γ i n o o' go hk hd hh

def bareCopy : Walk.Copy where
  mem := memberG true false
  sent := bareSent
  stages := stagesCov
  shape := shapeCov
  one := fun t γ i => by rw [bareSent_ne t i γ (by decide)]; exact sentAt_one le_rfl
  entry := fun t γ i n o j j' => by
    by_cases h : n = 3
    · subst h; rw [bareSent_three]; rfl
    · rw [bareSent_ne t i γ h]; exact Wit.sentAt_entry γ i n o j j'
  congr := congrCov
  causal := causalCov

end MoulinHelped.Packed.Ablation.Game.Cover
