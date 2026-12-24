import MoulinHelped.Adaptive.OnBytes.Witness.Quiet
import MoulinHelped.Adaptive.OnBytes.Witness.Run.PathCoins
/-! # What holds on each path -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ δ σ : Type}

namespace Always
variable {F : Finset (Party G)}
/-- The program calls for no fall, and it ends with the fallen set F. -/
def Calm (F : Finset (Party G)) : Prog (Vault G) Vault.Reply (β × Wires G) → Prop
  | .ret r => r.2.fallen = F | .draw _ k => ∀ b, Calm F (k b) | .ask x k => ¬ FallV x ∧ ∀ r, Calm F (k r)
theorem Calm.bind {f : β × Wires G → Prog (Vault G) Vault.Reply (γ × Wires G)} (h : ∀ r, r.2.fallen = F → Calm F (f r)) :
    ∀ {p : Prog (Vault G) Vault.Reply (β × Wires G)}, Calm F p → Calm F (p >>= f)
  | .ret r, u => h r u
  | .draw .., u => fun b => Calm.bind h (u b)
  | .ask .., u => ⟨u.1, fun r => Calm.bind h (u.2 r)⟩
def WS (F : Finset (Party G)) (p : W G β) : Prop := ∀ s, s.fallen = F → Calm F (p s)
theorem ws_bind {p : W G β} {f : β → W G γ} (u : WS F p) (v : ∀ x, WS F (f x)) : WS F (p >>= f) := fun s e => by
  have c : (p >>= f) s = p s >>= fun r => match r.1 with | some x => f x r.2 | none => .ret (none, r.2) := by
    show (p s >>= _) = _
    congr 1; funext r; rcases r with ⟨_ | x, s'⟩ <;> rfl
  rw [c]
  exact (u s e).bind fun ⟨r, s'⟩ e' => by cases r; exacts [e', v _ s' e']
theorem ws_pure (x : β) : WS F (pure x : W G β) := fun _ e => e
theorem ws_failure : WS F (failure : W G β) := fun _ e => e
theorem ws_got {f : Wires G → W G γ} (v : ∀ s, s.fallen = F → WS F (f s)) : WS F (get >>= f) := fun s e => v s e s e
theorem ws_set {s : Wires G} (e : s.fallen = F) : WS F (set s : W G PUnit) := fun _ _ => e
theorem ws_modify (f : Wires G → Wires G) (h : ∀ s, (f s).fallen = s.fallen := by exact fun _ => rfl) : WS F (modify f : W G PUnit) := fun s e => (h s).trans e
theorem ws_down (y : Vault G) (h : ¬ FallV y := by exact id) : WS F (down y) := fun _ e => ⟨h, fun _ => e⟩
theorem ws_hash (s p) : WS F (Hash s p : W G Bytes) := ws_down _
theorem ws_map {p : W G β} (f : β → γ) (u : WS F p) : WS F (f <$> p) := ws_bind u fun x => ws_pure (f x)
theorem ws_need (P : Prop) : WS F (need' P : W G Unit) := by unfold need'; split_ifs; exacts [ws_pure _, ws_failure]
theorem ws_ite {P : Prop} [Decidable P] {p q : W G β} (u : WS F p) (v : WS F q) : WS F (if P then p else q) := by split_ifs <;> assumption
theorem ws_mapM (f : δ → W G β) (u : ∀ x, WS F (f x)) : ∀ l : List δ, WS F (l.mapM f)
  | [] => ws_pure _
  | x :: l => by rw [List.mapM_cons]; exact ws_bind (u x) fun b => ws_bind (ws_mapM f u l) fun _ => ws_pure _
theorem ws_filterM (f : δ → W G Bool) (u : ∀ x, WS F (f x)) (l : List δ) : WS F (l.filterM f) := by
  unfold List.filterM
  refine ws_bind ?_ fun _ => ws_pure _
  suffices h : ∀ (l acc : List δ), WS F (List.filterAuxM f l acc) from h l []
  intro l
  induction l with
  | nil => intro acc; exact ws_pure _
  | cons x l ih => intro acc; exact ws_bind (u x) fun b => ih _
theorem ws_entry (l : Link G) (b : Message G) (f : Field G) : WS F (l.entry b f) := by
  unfold Link.entry
  split
  all_goals repeat' (first | exact ws_pure _ | exact ws_down _ | refine ws_map _ ?_ | refine ws_mapM _ (fun _ => ?_) _ | split)
theorem ws_message (l : Link G) (b : Message G) : WS F (l.message b) := by
  unfold Link.message
  refine ws_map _ (ws_mapM _ (fun f => ws_bind (ws_entry l b f) fun x => ?_) _)
  split
  all_goals repeat' (first | exact ws_pure _ | exact ws_down _ | refine ws_map _ ?_ | refine ws_mapM _ (fun _ => ?_) _)
theorem ws_put (l : Link G) (n : ℕ) (y : Response G) : WS F (l.put n y) := by
  unfold Link.put
  split
  exacts [ws_bind (ws_modify _) fun _ => ws_message _ _, ws_bind (ws_modify _) fun _ => ws_pure _]
theorem ws_spoiled (l : Link G) (x : Cut G) : WS F (l.spoiled x) := by
  unfold Link.spoiled
  refine ws_map _ (ws_filterM _ (fun y => ?_) _)
  dsimp only
  split
  all_goals first | exact ws_pure _ | exact ws_map _ (ws_down _)
theorem ws_keyed (k : Kit G) (l : Link G) (x : Cut G) (s : Wires G) : WS F (l.keyed k x s) := by
  unfold Link.keyed
  repeat' (first | exact ws_pure _ | exact ws_need _ | exact ws_down _ | exact ws_hash _ _ | refine ws_bind ?_ fun _ => ?_ | refine ws_map _ ?_ | refine ws_mapM _ (fun _ => ?_) _ | refine ws_ite ?_ ?_)
theorem ws_keyHash (key : KeyInfo) : WS F (keyHash (G := G) key) := by
  unfold keyHash
  repeat' (first | exact ws_down _ | exact ws_hash _ _ | refine ws_bind ?_ fun _ => ?_)
theorem ws_join {P : Prop} [Decidable P] {p q : W G β} {f : β → W G γ} (u : WS F p) (v : WS F q) (w : ∀ x, WS F (f x)) :
    WS F (if P then p >>= f else q >>= f) := ws_ite (ws_bind u w) (ws_bind v w)
theorem ws_facts (l : Link G) (x : Cut G) (s : Wires G) (c : Bytes) : WS F (l.facts x s c) := by
  unfold Link.facts
  repeat' (first | exact ws_pure _ | exact ws_down _ | refine ws_map _ ?_ | refine ws_ite ?_ ?_)
theorem ws_owing (l : Link G) (r : Broadcast G) : WS F (l.owing r) := by
  unfold Link.owing
  repeat' (first | exact ws_pure _ | exact ws_down _ | exact ws_hash _ _ | refine ws_bind ?_ fun _ => ?_ | refine ws_map _ ?_ | refine ws_ite ?_ ?_)
set_option maxHeartbeats 1000000 in
theorem ws_reply (k : Kit G) (l : Link G) (c a b) : WS F (l.reply k c a b) := by
  unfold Link.reply
  refine ws_got fun s _ => ws_bind (ws_need _) fun _ => ws_bind (ws_modify _) fun _ => ?_
  rcases l.cut a b with _ | x
  · exact ws_failure
  dsimp only
  suffices rest : WS F _ by
    rcases x.listed l.party with _ | y
    · exact rest
    · exact ws_bind (ws_entry _ _ _) fun _ => ws_bind (ws_need _) fun _ => rest
  refine ws_bind (ws_spoiled _ _) fun bad => ws_join (ws_hash _ _) (ws_pure _) fun rid => ws_bind (ws_facts _ _ _ _) fun m => ws_bind (ws_hash _ _) fun dg => ?_
  refine ws_join (ws_keyed _ _ _ _) (ws_pure _) fun l' => ws_join (ws_down _) (ws_pure _) fun a => ?_
  refine ws_ite (ws_bind (ws_down _) fun _ => ws_bind (ws_map _ (ws_down _)) fun wide => ?_) (ws_bind (ws_pure _) fun wide => ?_)
  all_goals
    refine ws_bind (ws_owing _ _) fun l₂ => ?_
    repeat' (first | exact ws_pure _ | exact ws_down _ | exact ws_put _ _ _ | exact ws_modify _ | refine ws_bind ?_ fun _ => ?_ | refine ws_map _ ?_ | refine ws_ite ?_ ?_)
theorem ws_start (k : Kit G) (j : Party G) (t : Task G) (keys : Party G → ℕ) (parts : List Bytes) (version : Bytes) (s : Wires G) : WS F (do
      need' (version = text "moulin-h-1")
      let c ← down .count
      let .sent b ← down (.start j t) | failure
      let l : Link G := { party := j, task := t, parts := parts, runBelow := .inl c, first := c, keys := keys }
      down (.sec (.source (k.host j)))
      let sent ← ((l.fields.filter (j ∈ ·.senders t)).flatMap (·.targets t j)).mapM fun i => do
        let key := ((s.committees.lookup (G.committee i)).elim [] (·.1) |>.drop (4 + 1568 * (G.point i - 1))).take 1568
        need' (k.K.key key)
        let some y ← down (.sec (.enc (if i ∈ s.fallen then .inr key else .inl (k.host i)))) | failure
        pure (i, y)
      if t.attempts = 0 then down (.sec (.source (k.host j)))
      let nonce ← down (.sec .nonce)
      let seeds ← (List.range (if j ∈ t.rounders then t.candidates else 0)).mapM fun _ => down (.sec .seed)
      let l := { l with nonce := nonce, seeds := seeds, sent := fun i => (sent.lookup i).getD ([], 0) }
      modify fun s => { s with links := s.links ++ [l] }
      l.put s.links.length (.sent b) : W G Bytes) := by
  refine ws_bind (ws_need _) fun _ => ws_bind (ws_down _) fun c => ws_bind (ws_down _) fun y => ?_
  cases y <;> try exact ws_failure
  refine ws_bind (ws_down _) fun _ => ws_bind (ws_mapM _ (fun i => ws_bind (ws_need _) fun _ => ws_bind (ws_down _) fun y => ?_) _) fun sent => ?_
  · cases y; exacts [ws_failure, ws_pure _]
  generalize (if j ∈ t.rounders then t.candidates else 0) = n
  suffices rest : WS F _ by
    split_ifs
    exacts [ws_bind (ws_down _) fun _ => rest, rest]
  exact ws_bind (ws_down _) fun nonce => ws_bind (ws_mapM _ (fun _ => ws_down _) _) fun seeds => ws_bind (ws_modify _) fun _ => ws_put _ _ _
theorem ws_opening (k : Kit G) (j d) : WS F (startRun k j d) := by
  unfold startRun
  refine ws_got fun s _ => ?_
  split
  swap; · exact ws_failure
  dsimp only
  split
  swap; · exact ws_failure
  split
  · exact ws_bind (ws_need _) fun _ => ws_start k j _ _ _ _ s
  · exact ws_bind (ws_keyHash _) fun _ => ws_bind (ws_need _) fun _ => ws_start k j _ _ _ _ s
  · exact ws_bind (ws_keyHash _) fun _ => ws_bind (ws_need _) fun _ => ws_start k j _ _ _ _ s
  · split
    swap; · exact ws_failure
    exact ws_bind (ws_keyHash _) fun _ => ws_bind (ws_need _) fun _ => ws_start k j _ _ _ _ s
  · exact ws_failure
theorem calm_answer (k : Kit G) (x : ByteMove G) (u : ∀ h, x ≠ .fall h) (s : Wires G) : Calm s.fallen (s.answer k x) := by
  cases x with
  | ora z => exact ⟨id, fun _ => rfl⟩
  | fn f =>
    cases f with
    | g w y =>
      refine ⟨id, fun z => ?_⟩
      show Calm _ ((dite _ _ _ : Prog (Vault G) Vault.Reply _) >>= _)
      split
      exacts [⟨id, fun _ => rfl⟩, rfl]
    | _ => exact ⟨id, fun _ => rfl⟩
  | fall h => exact (u h rfl).elim
  | committee ρ d =>
    refine (?_ : WS _ (act k (.committee ρ d))) s rfl
    refine ws_got fun s e => ws_bind (ws_hash _ _) fun _ => ws_bind (ws_need _) fun _ => ws_bind (ws_set ?_) fun _ => ws_pure _
    exact e
  | outside h ct y i j a b =>
    refine (?_ : WS _ (act k (.outside h ct y i j a b))) s rfl
    refine ws_got fun s e => ws_bind ?_ fun _ => ws_bind (ws_need _) fun _ => ws_bind (ws_set ?_) fun _ => ws_down _
    · cases y <;> exact ws_hash _ _
    · exact e
  | hedge y n => exact ws_bind (ws_down _) (fun _ => ws_pure _) s rfl
  | start j d => exact ws_opening k j d s rfl
  | refused c o =>
    refine (?_ : WS _ (act k (.refused c o))) s rfl
    refine ws_got fun s _ => ?_
    rcases s.links[c]? with _ | l
    · exact ws_failure
    refine ws_bind (ws_need _) fun _ => ws_map _ (ws_mapM _ (fun _ => ?_) _)
    exact ws_down _
  | reply c a b =>
    refine (?_ : WS _ (act k (.reply c a b))) s rfl
    refine ws_got fun s _ => ?_
    rcases s.links[c]? with _ | l
    exacts [ws_failure, ws_reply k l c a b]
  | abort c =>
    refine (?_ : WS _ (act k (.abort c))) s rfl
    refine ws_got fun s _ => ?_
    rcases s.links[c]? with _ | l
    · exact ws_failure
    refine ws_bind (ws_need _) fun _ => ws_bind (ws_modify _) fun _ => ws_bind (ws_down _) fun y => ?_
    cases y; exacts [ws_failure, ws_pure _]
  | sign c d =>
    refine (?_ : WS _ (act k (.sign c d))) s rfl
    refine ws_got fun s e => ?_
    rcases s.links[c]? with _ | l
    · exact ws_failure
    dsimp only
    split
    swap; · exact ws_failure
    refine ws_bind (ws_need _) fun _ => ws_bind (ws_down _) fun _ => ws_bind (ws_hash _ _) fun _ => ?_
    refine ws_ite ?_ ?_ <;> refine ws_bind (ws_down _ id) fun y => ?_ <;> (cases y <;> try exact ws_failure) <;> exact ws_bind (ws_set e) fun _ => ws_put _ _ _
def NoFall : StepCall G ⊕ SecretCall G → Prop | .inl (.fall _) => False | _ => True
theorem vault_noFall (x : Vault G) (u : ¬ FallV x) : Only NoFall (x.answer false) := by
  have sf (y : SecretCall G) : Only NoFall (safely y) := only_one (by exact trivial)
  have two {α β γ : Type} {p : Low G α} {q : Low G β} (f : α → β → γ) (a : Only NoFall p) (b : Only NoFall q) : Only NoFall (f <$> p <*> q) :=
    Only.bind (f := fun g : β → γ => g <$> q) (fun _ => b.map _) (a.map _)
  have arc (l : Link G) (o i j) : Only NoFall (l.streamsFor o i j) := by
    unfold Link.streamsFor
    refine Only.bind (fun _ => by exact trivial) (only_mapM (fun u => two _ ?_ ?_) _)
    all_goals dsimp only; split_ifs; exacts [sf _, sf _, trivial]
  have seeds (l : Link G) (L d) : Only NoFall (l.discloseSeeds false L d) := .map _ (only_mapM (fun _ => by exact sf _) _)
  have pads (b : Bool) (l : Link G) : Only NoFall (l.pads b) := .map _ (only_mapM (fun _ => two _ (.map _ (sf _)) (.map _ (sf _))) _)
  have round (l : Link G) (c y) : Only NoFall (l.round false c y) := by
    simp only [Link.round, Bool.false_eq_true, if_false]
    exact Only.bind (fun _ => by split_ifs <;> first | exact pads .. | exact trivial) (only_one (by exact trivial))
  have signed (l : Link G) (y j) : Only NoFall (l.signed y j) := two _ (.map _ (sf _)) (.map _ (sf _))
  have repad (l : Link G) : Only NoFall (l.repad false) :=
    .map _ (only_mapM (fun _ => Only.bind (fun _ => .map _ (by split_ifs <;> first | exact signed .. | exact trivial)) (signed ..)) _)
  cases x with
  | fall => exact (u trivial).elim
  | count | look => exact .map _ (only_one (by exact trivial))
  | ora | start | sign | peek => exact only_one (by exact trivial)
  | fastSign l c ts msg =>
    refine Only.bind (fun _ => ?_) (round l c _)
    exact only_one (by exact trivial)
  | owed l => exact repad l
  | sec y => exact sf y
  | audit l b => exact seeds ..
  | abort l =>
    show Only _ (match l.runBelow with | .inl e => _ | _ => _)
    rcases l.runBelow with e | e
    · refine ⟨trivial, fun y => ?_⟩
      rcases y with _ | _ | _ | ⟨keys, d⟩ <;> try trivial
      exact two _ (seeds ..) (.map _ (only_mapM (fun _ => by exact sf _) _))
    · trivial
  | step l r p =>
    show Only _ (l.runBelow.elim _ _)
    rcases l.runBelow with e | e
    · refine Only.bind (fun _ => ?_) (only_mapM (fun j => two _ (arc ..) (arc ..)) _)
      dsimp only
      split
      all_goals
        refine Only.bind (fun _ => ?_) ?_
        · cases l.wide
          exacts [⟨trivial, fun _ => trivial⟩, ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩]
        · first | exact only_mapM (fun _ => by exact sf _) _ | exact trivial
    · dsimp only [Sum.elim_inr]; split_ifs
      · refine Only.bind (fun _ => ?_) (round l _ _)
        exact only_one (by exact trivial)
      · exact only_one (by exact trivial)
theorem step_falls (y : StepCall G) (u : NoFall (.inl y)) (z : Stand G) : Leaves (fun r => r.2.falls = z.falls) (y.answer z) := by
  cases y with
  | fall => cases u
  | move x => rcases x with _ | _ | _ | _ | (_ | _ | _ | _) <;> exact Leaves.map _ (Leaves.of_forall (fun _ => rfl) _)
  | _ => exact Leaves.map _ (Leaves.of_forall (fun _ => rfl) _)
theorem handler_falls (k : Kit G) (x : Vault G) (u : ¬ FallV x) (m : (Mid G).σ × (Lows k).σ) :
    Leaves (fun r => r.2.1.2.falls = m.1.2.falls) (handler k x m) := by
  refine (hand_vault k x m.1.2 m.2).symm ▸ Leaves.map _ (Only.leaves (B := fun t : Stand G × (Lows k).σ => t.1.falls = m.1.2.falls) ?_ _ (vault_noFall x u) rfl)
  rintro (y | y) ⟨z, lo⟩ v b
  · exact Leaves.map _ (lv_via _ ((step_falls y v z).mono fun _ e => e.trans b))
  · exact Leaves.map _ (Leaves.bind (lv_any _) fun _ _ => b)
theorem calm_serve (k : Kit G) : ∀ {p : Prog (Vault G) Vault.Reply (β × Wires G)} (m : (Mid G).σ × (Lows k).σ), Calm F p →
    Leaves (fun r => r.1.2.fallen = F ∧ r.2.1.2.falls = m.1.2.falls) (p.serve (handler k) m)
  | .ret _, _, u => ⟨u, rfl⟩
  | .draw .., m, u => fun b => calm_serve k m (u b)
  | .ask x _, m, u => Leaves.bind (handler_falls k x u.1 m) fun r e => (calm_serve k r.2 (u.2 r.1)).mono fun _ c => ⟨c.1, c.2.trans e⟩
/-- The fallen sets agree and are borne. -/
def Borne {k : Kit G} (s : St k) : Prop := Agree s ∧ G.Bears s.wire.fallen
theorem borne_host (k : Kit G) (x : ByteMove G) (s : St k) (d : Drawn' s.safe) (a : Borne s) : Leaves (fun r => Borne (k := k) r.2) ((Γ k).host x s) := by
  by_cases u : ∃ h, x = .fall h
  · obtain ⟨h, rfl⟩ := u
    by_cases c : k.host h = h ∧ h ∉ s.wire.fallen ∧ G.Bears (s.wire.fallen ∪ k.places h)
    · rw [host_fall k s h a.1 d c.1 c.2.1 c.2.2]; exact ⟨agree_fell a.1 c.1, c.2.2⟩
    · rw [host_serve, show Wires.answer k (.fall h) s.1.1 = _ from fall_no k s.1.1 h c]; exact a
  · rw [host_serve]
    refine Leaves.map _ ((calm_serve k (s.1.2, s.2) (calm_answer k x (fun h e => u ⟨h, e⟩) s.1.1)).mono fun r c => ?_)
    have e : r.1.2.fallen = s.wire.fallen := c.1
    refine ⟨⟨?_, fun j m => ?_⟩, ?_⟩
    · exact (congrArg List.toFinset c.2).trans (a.1.1.trans e.symm)
    · exact e ▸ a.1.2 j (e ▸ m)
    · exact e ▸ a.2
/-- s' extends s, and keeps its lists of owners in step. -/
def Grown (s s' : Safe G) : Prop := Stays s s' ∧ (Listed s → Listed s')
theorem grown_answer (k : Kit G) (s₀ : Safe G) {s : Safe G} (h : Grown s₀ s) (x : SecretCall G) : Leaves (fun r => Grown s₀ r.2) (s.answer k true x) := by
  have keep {γ δ : Type} (p : Sf G γ) (f : γ → δ) : Leaves (fun r : δ × Safe G => Grown s₀ r.2) ((fun u => (f u, s)) <$> p) :=
    Leaves.map _ (Leaves.of_forall (fun _ => h) _)
  have src {s : Safe G} (h : Grown s₀ s) : Leaves (Grown s₀) (s.source true) := fun _ _ => h
  have next (n) : Leaves (fun r => Grown s₀ r.2) (s.next true n) := by
    unfold Safe.next Safe.room
    exact Leaves.bind (P := Grown s₀) (by split_ifs; exacts [src h, h]) fun s h => h
  have name {s : Safe G} (h : Grown s₀ s) (a b) : Grown s₀ { s with names := s.names ++ [a], namesOf := s.namesOf ++ [b] } :=
    ⟨⟨h.1.1, h.1.2.1.trans (List.prefix_append ..), h.1.2.2.1, h.1.2.2.2.trans (List.prefix_append ..)⟩, fun l => ⟨(h.2 l).1, by simp [(h.2 l).2]⟩⟩
  have rev (coins) : ∀ (l : List ℕ) {s : Safe G}, Grown s₀ s → Leaves (Grown s₀) (l.foldlM (Safe.reveal coins) s) := fun l => by
    induction l with
    | nil => exact id
    | cons n l ih =>
      intro s h
      rw [List.foldlM_cons]
      refine Leaves.bind (P := Grown s₀) ?_ fun _ => ih
      unfold Safe.reveal
      cases (s.sources[n]?.filter _)
      exacts [h, fun _ => h]
  cases x with
  | source g => exact Leaves.map _ (src (s := { s with owner := some g }) h)
  | nonce => exact next 64
  | seed => exact Leaves.map _ ((next 64).mono fun r h => name h _ _)
  | enc y =>
    cases y with
    | inr key => exact Leaves.map _ (next 32)
    | inl g =>
      simp only [Safe.answer]
      cases s.owner with
      | none => exact h
      | some o =>
        simp only [Option.elim_some, if_true]
        exact Leaves.bind (next 32) fun r h' => Leaves.map _ (Leaves.of_forall (fun y => by cases y <;> exact h') _)
  | pair g ct n a b => exact Leaves.bind (lv_any _) fun _ _ => Leaves.bind (lv_any _) fun _ _ =>
      ⟨⟨h.1.1.trans (List.prefix_append ..), h.1.2.1, h.1.2.2.1.trans (List.prefix_append ..), h.1.2.2.2⟩, fun l => ⟨by simp [(h.2 l).1], (h.2 l).2⟩⟩
  | run n y => exact Leaves.map _ (Leaves.of_forall (fun _ => name h _ _) _)
  | draws n x => simp only [Safe.answer]; cases x.input; exacts [h, keep _ _]
  | refused n x =>
    cases x with
    | inl x => simp only [Safe.answer]; cases x.input; exacts [h, keep _ _]
    | inr x => exact keep _ _
  | fall g a b => exact Leaves.bind (lv_any _) fun _ _ => Leaves.bind (rev _ _ h) fun _ h' => h'
  | hedge | disclose => exact h
  | _ => exact keep _ _
theorem grown_host (k : Kit G) (s₀ : Safe G) (x : ByteMove G) (s : St k) (h : Grown s₀ s.safe) : Leaves (fun r => Grown s₀ r.2.2.1) ((Γ k).host x s) := by
  rw [host_serve]
  refine Leaves.map _ (lv_snd (B := fun m : (Mid G).σ × (Lows k).σ => Grown s₀ m.2.1) _ (fun q m h => ?_) _ _ h)
  refine Leaves.map _ (lv_snd (B := fun l : (Lows k).σ => Grown s₀ l.1) _ (fun y l h => ?_) _ _ h)
  cases y with
  | inl y => exact lv_right (Leaves.map _ (lv_fst (P := fun r : y.Reply × Safe G => Grown s₀ r.2) _ (grown_answer k s₀ h y) _))
  | inr z => exact fun _ => h
theorem along {k : Kit G} {g : Tab k} {B : St k → Prop} (H : ∀ x s, B s → Leaves (fun r => B r.2) ((Γ k).host x s)) {s l s'} (p : Path k g s l s') (b : B s) : B s' := by
  induction p with
  | nil => exact b
  | cons s x r s' l s'' a _ ih => exact ih (Threshold.Witness.leaves_support (P := fun r : _ × St k => B r.2) g _ (lv_via _ (H x s b)) _ a)
end Always
open Always in
theorem onEachPath : OnEachPath := fun G k g => by
  have same (s : Safe G) : Grown s s := ⟨⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl⟩, id⟩
  refine ⟨fun pk s r => ?_, fun s l s' p => (along (B := fun t => Grown s.safe t.safe) (grown_host k _) p (same _)).1⟩
  have d := drawn_reached r
  obtain ⟨s₀, l, a, p⟩ := r
  obtain ⟨h1, h2, h3⟩ := first_state a
  have b := along (B := fun t => Drawn' t.safe ∧ Borne t) (fun x s u => (drawn_host k x s u.1).and (borne_host k x s u.1 u.2)) p
    ⟨by rw [Drawn', h3]; rfl, ⟨by rw [h1, h2]; rfl, by simp [h1]⟩, fun ρ => by simp [h1]⟩
  have l₀ : Listed (St.safe s₀) := Threshold.Witness.leaves_support (P := fun r : _ × St k => Listed r.2.safe) g _
    (lv_via _ (show Leaves _ ((Γ k).first ()) from fun _ => ⟨rfl, rfl⟩)) _ a
  exact ⟨b.2.1, d, (along (B := fun t => Grown (St.safe s₀) t.safe) (grown_host k _) p (same _)).2 l₀, b.2.2⟩
end MoulinHelped.Adaptive.OnBytes.Witness
