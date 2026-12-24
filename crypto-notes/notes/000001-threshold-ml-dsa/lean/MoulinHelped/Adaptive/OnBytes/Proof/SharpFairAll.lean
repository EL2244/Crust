-- Counterpart under static corruption: `MoulinHelped.Proof.SharpFairAll`.
import MoulinHelped.Proof.LinkCountZero
import MoulinHelped.Adaptive.OnBytes.Proof.SharpFairRules
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Fairly
open Classical Finset Shared.Games Moulin.Proof Common Shared.Gauss
open MoulinHelped.Linking.Count (calls0_bind calls0_mapM calls0_seq calls0_map calls0_ask)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {k : Kit G} {l : Link G} {L : Got} {α : Type}

theorem j_entry (b : Message G) (f : Field G) : J (l.entry b f) L := by
  unfold Link.entry
  split <;> try exact j_pure
  split
  · exact j_map (j_loop _ fun _ _ _ _ => j_down)
  · exact j_map (j_loop _ fun _ _ _ _ => j_down)
  · exact j_down
theorem j_message (b : Message G) : J (l.message b) L := by
  refine j_map (j_loop _ fun f m _ _ => j_then (j_entry b f) fun x _ _ _ => ?_)
  cases f <;> first | exact j_pure | exact j_map (j_loop _ fun _ _ _ _ => j_down)
theorem j_put (h : Good L l) (c : ℕ) (y : Response G) : J (l.put c y) L := by
  cases y <;> first
    | exact j_modify (fun s i => inv_set (by exact h) c s i) (j_message _) | exact j_modify (fun s i => inv_set (by exact h) c s i) j_pure
theorem j_spoiled (x : Cut G) : J (l.spoiled x) L := by
  refine j_map (j_filterM _ ?_)
  rintro ⟨⟨f, j⟩, y⟩ L
  cases f <;> first | exact j_pure | exact j_map j_down
theorem j_keyed {x : Cut G} (h : ∀ f j ct, ((f, j), ct) ∈ x.ps → ct.length = 1568 ∧ l.sent j ∈ L ∧ (l.sent j).1.length = 1568)
    (s : Wires G) : J (l.keyed k x s) L fun l' _ => l'.n = l.n := by
  unfold Link.keyed
  refine j_ite (P := fun _ _ => True) (by split_ifs; exacts [j_pure, j_hash _ _]) fun y L₁ u _ => j_need fun _ => ?_
  refine j_then (j_loop _ ?_) fun got _ _ _ => j_then (j_loop _ fun _ _ _ _ => j_map j_down) fun _ _ _ _ => j_pure rfl
  rintro ⟨⟨f, j⟩, ct⟩ m L₂ v
  obtain ⟨a, b, c⟩ := h f j ct m
  refine j_need fun _ => j_map (j_down ⟨?_, (l.sent j).1, v (u b), ?_⟩)
  all_goals split_ifs <;> rw [tails_two _ ‹_› ‹_›] <;> simp
theorem j_two {β γ δ : Type} {p : W G δ} {q r : W G γ} {f : γ → W G β} {c : Prop} [Decidable c] (hp : J p L) (hq : ∀ L, J q L) (hr : J r L)
    (u : ∀ x L', J (f x) L') : J (if c then p >>= fun _ => q >>= f else r >>= f) L := by
  split_ifs
  exacts [j_then hp fun _ _ _ _ => j_then (hq _) fun x _ _ _ => u x _, j_then hr fun x _ _ _ => u x _]
theorem j_owing (r : Broadcast G) : J (l.owing r) L fun l' _ => l'.n = l.n := by
  unfold Link.owing; split_ifs
  · exact j_then (j_hash _ _) fun _ _ _ _ => by rw [map_eq_pure_bind]; exact j_then j_down fun _ _ _ _ => j_pure rfl
  · exact j_pure rfl
  · rw [map_eq_pure_bind]; exact j_then j_down fun _ _ _ _ => j_pure rfl
  · exact j_pure rfl
set_option maxHeartbeats 800000 in
theorem j_reply (h : Good L l) (c : ℕ) (common private' : Bytes) : J (l.reply k c common private') L := by
  unfold Link.reply
  refine j_get fun s _ => j_need fun _ => j_modify (fun s i => inv_set (by exact h) c s i) ?_
  rcases e : l.cut common private' with _ | x
  · exact j_fail
  dsimp only
  suffices rest : ∀ L', L ⊆ L' → J _ L' by
    rcases x.listed l.party with _ | y
    · exact rest _ (List.Subset.refl _)
    · exact j_then (j_entry _ _) fun _ _ u _ => j_need fun _ => rest _ u
  refine fun L₁ u₁ => j_then (j_spoiled x) fun bad L₂ u₂ _ => j_ite (P := fun _ _ => True)
    (by split_ifs; exacts [j_hash _ _, j_pure]) fun rid L₀ u₀ _ => j_then (P := fun _ _ => True)
    (by unfold Link.facts; split_ifs; exacts [j_map j_down, j_pure, j_pure])
    fun fm L₃ u₃ _ => j_then (j_hash _ _) fun dg L₄ u₄ _ => ?_
  refine j_ite (P := fun l' _ => l'.n = l.n + 1) ?_ fun l' _ _ h' => ?_
  · split_ifs with z
    swap; · exact j_pure rfl
    refine j_keyed (fun f j ct m => ?_) s
    obtain ⟨a, b, g⟩ := ((((h.mono u₁).mono u₂).mono u₀).mono u₃).mono u₄ (Nat.succ.inj z)
    obtain ⟨m₁, m₂, m₃⟩ := cut_mem e m
    rw [Link.fields, if_pos b, Nat.succ.inj z] at m₁
    obtain ⟨p, q⟩ := first_caps m₁ m₂
    exact ⟨by rw [m₃, p]; rfl, g j q⟩
  refine j_ite (P := fun _ _ => True) (by split_ifs; exacts [j_down, j_pure]) fun a _ _ _ => ?_
  refine j_two j_down (fun _ => j_map j_down) j_pure fun w _ => ?_
  refine j_then (j_owing _) fun l₂ _ _ h₂ => ?_
  refine j_then j_down fun before _ _ _ => j_then j_down fun said _ _ _ => j_then j_down fun now _ _ _ => j_modify (fun _ i => i) ?_
  have z {P : Prop} (e : l₂.n = 0) : P := by have : l₂.n = l'.n := h₂; omega
  split_ifs
  all_goals first
    | exact j_modify (fun _ i => i) (j_put (by exact fun e => z e) c _) | exact j_put (by exact fun e => z e) c _
    | exact j_modify (fun _ i => i) (j_put (by exact fun e => nomatch e) c _) | exact j_put (by exact fun e => nomatch e) c _
theorem lookup_of {β : Type} {P : β → Prop} {u : List (Party G)} {out : List (Party G × β)}
    (h : List.Forall₂ (fun i y => y.1 = i ∧ P y.2) u out) {j} (m : j ∈ u) (d : β) : P ((out.lookup j).getD d) := by
  induction h with
  | nil => cases m
  | @cons i y u out a _ ih =>
    obtain ⟨i', y⟩ := y
    by_cases e : j = i'
    · subst e; simpa using a.2
    · rw [List.lookup_cons, beq_false_of_ne e]
      exact ih ((List.mem_cons.1 m).resolve_left fun v => e (v.trans a.1.symm))
theorem j_start (j : Party G) (t : Task G) (keys : Party G → ℕ) (parts : List Bytes) (version : Bytes) (s : Wires G) : J (do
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
      l.put s.links.length (.sent b) : W G Bytes) L := by
  refine j_need fun _ => j_then j_down fun c _ _ _ => j_then j_down fun y _ _ _ => ?_
  cases y <;> try exact j_fail
  refine j_then j_down fun _ _ _ _ => j_then (j_mapM (P := fun i (y : Party G × Bytes × ℕ) L => y.1 = i ∧ y.2 ∈ L ∧ y.2.1.length = 1568) _
    (fun _ _ _ _ u p => ⟨p.1, u p.2.1, p.2.2⟩) fun i _ _ _ => j_need fun _ => j_then (j_enc _) fun y _ _ p => ?_) fun sent L₁ _ e => ?_
  · cases y; exacts [j_fail, j_pure ⟨rfl, p _ rfl⟩]
  generalize (if j ∈ t.rounders then t.candidates else 0) = n
  suffices rest : ∀ L', L₁ ⊆ L' → J _ L' by
    split_ifs
    exacts [j_then j_down fun _ _ u _ => rest _ u, rest _ (List.Subset.refl _)]
  refine fun L₂ u₂ => j_then j_down fun nonce L₃ u₃ _ => j_then (j_loop _ fun _ _ _ _ => j_down) fun seeds L₄ u₄ _ => ?_
  have g (i) (m : i ∈ sends t j) := lookup_of (P := fun y => y ∈ L₄ ∧ y.1.length = 1568)
    (e.imp fun _ _ p => ⟨p.1, u₄ (u₃ (u₂ p.2.1)), p.2.2⟩) m ([], 0)
  exact j_modify (fun s i => inv_add (fun _ => ⟨rfl, rfl, g⟩) s i) (j_put (fun _ => ⟨rfl, rfl, g⟩) _ _)
theorem j_keyHash (key : KeyInfo) : J (keyHash (G := G) key) L :=
  j_then j_down fun _ _ _ _ => j_then (j_hash _ _) fun _ _ _ _ => j_hash _ _
theorem j_opening (j : Party G) (data : Bytes) : J (startRun k j data) L := by
  unfold startRun
  refine j_get fun s _ => ?_
  split
  swap; · exact j_fail
  dsimp only
  split
  swap; · exact j_fail
  split
  · exact j_need fun _ => j_start j _ _ _ _ s
  · exact j_then (j_keyHash _) fun _ _ _ _ => j_need fun _ => j_start j _ _ _ _ s
  · exact j_then (j_keyHash _) fun _ _ _ _ => j_need fun _ => j_start j _ _ _ _ s
  · split
    swap; · exact j_fail
    exact j_then (j_keyHash _) fun _ _ _ _ => j_need fun _ => j_start j _ _ _ _ s
  · exact j_fail
theorem j_act (x : ByteMove G) : J (act k x) L := by
  cases x with
  | committee ρ data =>
    exact j_get fun s i => j_then (j_hash _ _) fun _ _ u _ => j_need fun _ => j_set (fun l m => (i l m).mono u) j_pure
  | outside h ct y i j low high =>
    refine j_get fun s i => j_then (P := fun _ _ => True) (by cases y <;> exact j_hash _ _) fun x _ u _ =>
      j_need fun c => j_set (fun l m => (i l m).mono u) (j_down ?_)
    show ct ∈ tails (encode ([_, _, x] ++ [low, high]))
    rw [tails_two _ c.2.2.1 c.2.2.2.1]; simpa [or_comm] using c.2.2.2.2
  | hedge y n => exact j_then j_down fun _ _ _ _ => j_pure
  | refused c o =>
    refine j_get fun s i => ?_
    rcases s.links[c]? with _ | l
    exacts [j_fail, j_need fun _ => j_map (j_loop (l.streamIds o) fun x _ _ _ => j_down (x := .sec (.refused x.1 x.2)))]
  | start j data => exact j_opening j data
  | reply c common private' =>
    refine j_get fun s i => ?_
    rcases e : s.links[c]? with _ | l
    exacts [j_fail, j_reply (i l (List.mem_of_getElem? e)) c common private']
  | abort c =>
    refine j_get fun s i => ?_
    rcases e : s.links[c]? with _ | l
    · exact j_fail
    have h := i l (List.mem_of_getElem? e)
    refine j_need fun _ => j_modify (fun s i => inv_set (by exact h) c s i) (j_then j_down fun y _ _ _ => ?_)
    cases y; exacts [j_fail, j_pure]
  | sign c data =>
    refine j_get fun s i => ?_
    rcases e : s.links[c]? with _ | l
    · exact j_fail
    have h := i l (List.mem_of_getElem? e)
    dsimp only
    split
    swap; · exact j_fail
    next ha =>
    have z {P : Prop} (e : l.n = 0) : P := by have := (h e).1; rw [show l.runBelow = _ from congrArg Prod.snd ha] at this; cases this
    refine j_need fun _ => j_then j_down fun _ _ u₁ _ => j_then (j_hash _ _) fun _ _ u₂ _ =>
      j_ite (P := fun _ _ => True) (by split_ifs <;> exact j_down) fun y _ u₃ _ => ?_
    cases y <;> try exact j_fail
    exact j_set (inv_add (by exact fun e => z e) s fun l m => (((i l m).mono u₁).mono u₂).mono u₃) (j_put (by exact fun e => z e) _ _)
  | _ => exact j_fail
theorem j_fall (h : Party G) : J (fallHost k h) L := by
  refine j_get fun s i => j_need fun _ => j_set (fun l m => ?_) j_down
  obtain ⟨l', m', rfl⟩ := List.mem_map.1 m
  split_ifs
  exacts [i l' m', i l' m']
theorem answer_obeys (x : ByteMove G) (s : Wires G) (i : Inv L s) : Obeys onVault L (Wires.answer k x s) fun r L' => Inv L' r.2 := by
  have e (x : ByteMove G) : Obeys onVault L (act k x s) fun r L' => Inv L' r.2 := (j_act x s i).mono fun _ _ r => r.2.1
  cases x with
  | ora z => exact ⟨trivial, fun _ _ => i⟩
  | fn f =>
    cases f with
    | g w y =>
      refine ⟨trivial, fun z _ => ?_⟩
      show Obeys _ L ((·, s) <$> (dite _ _ _)) _
      split
      exacts [⟨trivial, fun _ _ => i⟩, i]
    | _ => exact ⟨trivial, fun _ _ => i⟩
  | fall h => exact (j_fall h s i).mono fun _ _ r => r.2.1
  | _ => simp only [Wires.answer]; exact e _

def loud : StepCall G ⊕ SecretCall G → Bool | .inr (.pair ..) | .inr (.outside ..) | .inr (.enc _) => true | _ => false
theorem arc_quiet (l : Link G) (o i j : Party G) : Law.Calls loud (l.streamsFor o i j) 0 := by
  unfold Link.streamsFor
  refine calls0_bind (calls0_mapM _ (fun u => calls0_seq (calls0_map _ ?_) ?_) _) fun _ => trivial
  all_goals
    dsimp only
    split_ifs
    exacts [calls0_ask rfl, calls0_ask rfl, trivial]
theorem seeds_quiet (ideal : Bool) (l : Link G) (c : List ℕ) (d : ℕ → Pair) : Law.Calls loud (l.discloseSeeds ideal c d) 0 :=
  calls0_map _ (calls0_mapM _ (fun _ => by exact calls0_ask rfl) _)
theorem pads_quiet (ideal : Bool) (l : Link G) : Law.Calls loud (l.pads ideal) 0 :=
  calls0_map _ (calls0_mapM _ (fun _ => calls0_seq (calls0_map _ (calls0_ask rfl)) (calls0_ask rfl)) _)
theorem round_quiet (ideal : Bool) (l : Link G) (c y) : Law.Calls loud (l.round ideal c y) 0 := by
  unfold Link.round
  split_ifs
  · exact pads_quiet ..
  · refine calls0_bind (calls0_ask rfl) fun b => ?_
    split_ifs; exacts [pads_quiet .., trivial]
theorem repad_quiet (ideal : Bool) (l : Link G) : Law.Calls loud (l.repad ideal) 0 := by
  have two (y j) : Law.Calls loud (l.signed y j) 0 := calls0_seq (calls0_map _ (calls0_ask rfl)) (calls0_ask rfl)
  refine calls0_map _ (calls0_mapM _ (fun j => calls0_bind (two _ j) fun _ => calls0_map _ ?_) _)
  split_ifs; exacts [two _ j, trivial]
theorem vault_obeys (ideal : Bool) (x : Vault G) (o : onVault.ok L x) :
    Obeys onLow L (x.answer ideal) fun r L' => onVault.fit x r ∧ onVault.upd L x r = L' := by
  have q {β : Type} {p : Low G β} (h : Law.Calls loud p 0) : Obeys onLow L p fun _ L' => True ∧ L = L' := by
    refine (obeys_quiet (w := onLow) ?_ h).mono fun _ _ e => ⟨trivial, e.symm⟩
    rintro (x | x) e m
    · exact ⟨trivial, fun _ => rfl⟩
    · cases x <;> first | exact ⟨trivial, fun _ => rfl⟩ | cases e
  cases x with
  | sec y free => exact ⟨o, fun r f => ⟨f, rfl⟩⟩
  | ora z => exact q (calls0_ask rfl)
  | count => exact q (calls0_map _ (calls0_ask rfl))
  | look => exact q (calls0_map _ (calls0_ask rfl))
  | start j t => exact q (calls0_ask rfl)
  | sign c ts msg => exact q (calls0_ask rfl)
  | peek c r => exact q (calls0_ask rfl)
  | owed l => exact q (repad_quiet ..)
  | fastSign l c ts msg => exact q (calls0_bind (round_quiet ..) fun _ => calls0_ask rfl)
  | step l r p =>
    refine q ?_
    show Law.Calls _ (l.runBelow.elim _ _) 0
    rcases l.runBelow with e | e
    · refine calls0_bind (calls0_mapM _ (fun j => calls0_seq (calls0_map _ (arc_quiet l _ _ _)) (arc_quiet l _ _ _)) _) fun _ => ?_
      have wide (x p d) : Law.Calls loud (wideStep ideal x e r p d) 0 := by
        unfold wideStep
        split_ifs
        · refine calls0_bind (calls0_ask rfl) fun _ => calls0_bind (calls0_ask rfl) fun _ => calls0_bind (calls0_ask rfl) fun _ => ?_
          split_ifs
          exacts [trivial, calls0_map _ (calls0_ask rfl)]
        · exact calls0_bind (calls0_ask rfl) fun _ => calls0_ask rfl
      dsimp only
      rcases l.wide with _ | x <;> split_ifs <;> repeat' (first
        | exact calls0_ask rfl
        | exact wide ..
        | exact calls0_mapM _ (fun _ => by exact calls0_ask rfl) _
        | trivial
        | refine calls0_bind ?_ fun _ => ?_)
    · dsimp only [Sum.elim_inr]; split_ifs
      exacts [calls0_bind (round_quiet ..) fun _ => calls0_ask rfl, calls0_ask rfl]
  | abort l =>
    refine q ?_
    show Law.Calls _ (match l.runBelow with | .inl e => _ | _ => _) 0
    rcases l.runBelow with e | e
    · refine calls0_bind (calls0_ask rfl) fun y => ?_
      rcases y with _ | _ | _ | ⟨keys, d⟩
      all_goals first
        | trivial
        | exact calls0_seq (calls0_map _ (seeds_quiet _ _ _ _)) (calls0_map _ (calls0_mapM _ (fun _ => by exact calls0_ask rfl) _))
    · trivial
  | audit l b => exact q (seeds_quiet _ _ _ _)
  | fall h P F links =>
    exact q (calls0_bind (calls0_mapM _ (fun _ => calls0_map _ (by exact calls0_ask rfl)) _) fun _ => calls0_map _ (calls0_ask rfl))
theorem wire_obeys (A : ByteAdversary G α) (pk : Party G → Bytes) : Obeys onVault [] ((wire k α).run A pk) fun _ _ => True :=
  obeys_run (w := idle _) (m := ()) (wire k α) (fun _ L s => Inv L s) (fun _ m => (List.not_mem_nil m).elim)
    (fun x s _ _ i _ => ((answer_obeys x s i).mono fun _ _ r => ⟨trivial, r⟩).inl) (fun _ _ _ => trivial) fun _ => obeys_idle _
theorem vault_run {B : (Party G → Bytes) → Prog (Vault G) Vault.Reply α} (h : ∀ pk, Obeys onVault [] (B pk) fun _ _ => True)
    (pk : Party G → Bytes) : Obeys onLow [] ((vault false _ α).run B pk) fun _ _ => True := by
  refine obeys_run (vault false _ α) (fun L L' _ => L = L') rfl ?_ (fun _ _ _ => trivial) h
  rintro x s L _ rfl o
  exact (vault_obeys false x o).inl.bind fun _ _ r => r
theorem core_run (last : α → Stand G → X Bool) {B : (Party G → Bytes) → Low G α} (h : ∀ pk, Obeys onLow [] (B pk) fun _ _ => True)
    (pk : Party G → Bytes) : Obeys onSec [] ((core last).run B pk) fun _ _ => True := by
  refine obeys_run (core last) (fun L L' _ => L = L') rfl ?_ (fun _ _ _ => (obeys_inr _).mono fun _ _ _ => trivial) h
  rintro (x | x) s L _ rfl o
  exacts [(obeys_inr _).mono fun _ _ e => ⟨trivial, e.symm⟩, ⟨o, fun r f => ⟨f, rfl⟩⟩]
end MoulinHelped.Adaptive.OnBytes.Linking.Fairly
namespace MoulinHelped.Adaptive.OnBytes.Linking
open Shared.Gauss MoulinHelped.Adaptive.OnBytes.Linking.Fairly
theorem wireFair : WireFair := fun G k α last A _ pk => by
  unfold above
  rw [tools.composes, tools.composes]
  exact fair_of (core_run last (vault_run (wire_obeys A)) pk)
end MoulinHelped.Adaptive.OnBytes.Linking
