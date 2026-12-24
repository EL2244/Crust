import MoulinHelped.Counted.Proof.Forgery.RoomLow
import MoulinHelped.Proof.LinkCountWalk
open Cost MoulinHelped.Counted.Programs
noncomputable section
namespace MoulinHelped.Counted.Forgery.Room
open Classical Shared.Games Moulin.Proof MoulinHelped Common MoulinHelped.Counted.Programs MoulinHelped.Linking
variable {G : Setup} {α β ι : Type} {k : Kit G} {l : Link G} {n : ℕ}

def rare : Vault G → ℕ | .step .. | .abort _ => 1 | _ => 0
def Few (n : ℕ) (p : W G β) : Prop := ∀ s, Pays rare (p s) n Any
theorem few_pure {x : β} : Few n (pure x : W G β) := fun _ => trivial
theorem few_fail : Few n (failure : W G β) := fun _ => trivial
theorem Few.bind {p : W G α} {f : α → W G β} {a b : ℕ} (h : Few a p) (u : ∀ x, Few b (f x)) (e : a + b ≤ n) : Few n (p >>= f) := fun s =>
  Pays.bind (h s) (m := b) (fun r _ => by
    rcases r with ⟨_ | x, s'⟩
    exacts [trivial, u x s']) e
theorem few_then {p : W G α} {f : α → W G β} (h : Few 0 p) (u : ∀ x, Few n (f x)) : Few n (p >>= f) := h.bind u (Nat.zero_add _).le
theorem few_map {p : W G α} {f : α → β} (h : Few 0 p) : Few n (f <$> p) := few_then (f := fun x => pure (f x)) h fun _ => few_pure
theorem few_get : Few n (get : W G _) := fun _ => trivial
theorem few_set {s : Wires G} : Few n (set s : W G _) := fun _ => trivial
theorem few_modify {u : Wires G → Wires G} : Few n (modify u : W G _) := fun _ => trivial
theorem few_need {p : Prop} : Few n (need' p : W G _) := by unfold need'; split_ifs; exacts [few_pure, few_fail]
theorem few_down {x : Vault G} (h : rare x ≤ n := by exact Nat.zero_le _) : Few n (down x) := fun _ => ⟨h, fun _ => trivial⟩
theorem few_hash {w : String} {p : List Bytes} : Few n (Hash w p : W G Bytes) := few_down
theorem few_ite {p q : W G α} {f : α → W G β} {x : Prop} [Decidable x] (h : Few 0 p) (h' : Few 0 q) (u : ∀ x, Few n (f x)) :
    Few n (if x then p >>= f else q >>= f) := by split_ifs; exacts [few_then h u, few_then h' u]
theorem few_mapM {f : ι → W G α} (h : ∀ i, Few 0 (f i)) (L : List ι) : Few n (L.mapM f) := by
  induction L with
  | nil => exact few_pure
  | cons i L ih => rw [List.mapM_cons]; exact few_then (h i) fun _ => Few.bind (b := 0) ih (fun _ => few_pure) le_rfl
theorem few_filterM {f : ι → W G Bool} (h : ∀ i, Few 0 (f i)) (L : List ι) : Few 0 (L.filterM f) := by
  suffices u : ∀ (L acc : List ι), Few 0 (List.filterAuxM f L acc) by
    unfold List.filterM; exact few_then (u L []) fun _ => few_pure
  intro L; induction L with
  | nil => exact fun _ => few_pure
  | cons i L ih => exact fun acc => few_then (h i) fun _ => ih _

theorem few_entry (b : Message G) (f : Field G) : Few 0 (l.entry b f) := by
  unfold Link.entry
  split <;> try exact few_pure
  split
  exacts [few_map (few_mapM (fun _ => by exact few_down) _), few_map (few_mapM (fun _ => by exact few_down) _), few_down]
theorem few_message (b : Message G) : Few 0 (l.message b) := by
  refine few_map (few_mapM (fun f => few_then (few_entry b f) fun x => ?_) _)
  cases f <;> first | exact few_pure | exact few_map (few_mapM (fun _ => by exact few_down) _)
theorem few_put (c : ℕ) (y : Response G) : Few 0 (l.put c y) := by
  cases y <;> first | exact few_then few_modify fun _ => few_message _ | exact few_then few_modify fun _ => few_pure
theorem few_spoiled {x : Cut G} : Few 0 (l.spoiled x) := by
  refine few_map (few_filterM ?_ _)
  rintro ⟨⟨f, j⟩, y⟩
  cases f <;> first | exact few_pure | exact few_map few_down
theorem few_keyed {x : Cut G} (s : Wires G) : Few 0 (l.keyed k x s) := by
  unfold Link.keyed
  refine few_ite few_pure few_hash fun y => few_then (few_mapM ?_ _) fun got => few_then (few_mapM (fun _ => few_map few_down) _) fun _ => few_pure
  rintro ⟨⟨f, j⟩, ct⟩
  exact few_then few_need fun _ => few_map few_down
theorem few_facts {x : Cut G} {s y} : Few 0 (l.facts x s y) := by
  unfold Link.facts; split_ifs
  exacts [few_map few_down, few_pure, few_pure]
theorem few_owing {r} : Few 0 (l.owing r) := by
  unfold Link.owing; split_ifs
  exacts [few_then few_hash fun _ => few_map few_down, few_pure, few_map few_down, few_pure]
theorem few_keyHash (key : KeyInfo) : Few 0 (keyHash (G := G) key) := few_then few_down fun _ => few_then few_hash fun _ => few_hash
theorem few_reply (c : ℕ) (common private' : Bytes) : Few 1 (l.reply k c common private') := by
  unfold Link.reply
  refine few_then few_get fun s => few_then few_need fun _ => few_then few_modify fun _ => ?_
  rcases l.cut common private' with _ | x
  · exact few_fail
  dsimp only
  suffices rest : Few 1 _ by
    rcases x.listed l.party with _ | y
    · exact rest
    · exact few_then (few_entry _ _) fun _ => few_then few_need fun _ => rest
  refine few_then few_spoiled fun bad => few_ite few_hash few_pure fun rid => few_then few_facts fun m => few_then few_hash fun dg =>
    few_ite (few_keyed s) few_pure fun l' => few_ite few_down few_pure fun a => few_then few_owing fun l₂ => few_then few_down fun before =>
    Few.bind (b := 0) (few_down le_rfl) (fun said => few_then few_down fun now => ?_) le_rfl
  by_cases e : before.2.length < now.2.length
  · rw [if_pos e]; exact few_then few_modify fun _ => few_put c _
  · rw [if_neg e]; exact few_put c _
theorem few_opening (j : Party G) (data : Bytes) : Few 0 (startRun k j data) := by
  unfold startRun
  refine few_then few_get fun s => ?_
  split
  swap; · exact few_fail
  dsimp -zeta only
  extract_lets home points jp
  split
  swap; · exact few_fail
  extract_lets S numbers held
  have rest (y) : Few 0 (jp y) := by
    refine few_then few_need fun _ => few_then few_down fun c => few_then few_down fun y => ?_
    cases y <;> try exact few_fail
    refine few_then few_down fun _ => few_then (few_mapM (fun i => few_then few_need fun _ => few_then few_down fun y => ?_) _) fun sent => ?_
    · cases y; exacts [few_fail, few_pure]
    generalize (if j ∈ Task.rounders _ then _ else 0 : ℕ) = n
    dsimp only
    suffices rest : Few 0 _ by
      split_ifs
      exacts [few_then few_down fun _ => rest, rest]
    exact few_then few_down fun nonce => few_then (few_mapM (fun _ => by exact few_down) _) fun seeds => few_then few_modify fun _ => few_put _ _
  split
  · exact few_then few_need fun _ => rest _
  · exact few_then (few_keyHash _) fun _ => few_then few_need fun _ => rest _
  · exact few_then (few_keyHash _) fun _ => few_then few_need fun _ => rest _
  · split
    swap; · exact few_fail
    exact few_then (few_keyHash _) fun _ => few_then few_need fun _ => rest _
  · exact few_fail
theorem few_act (x : ByteMove G) : Few 1 (act k x) := by
  cases x with
  | committee ρ data => exact few_then few_get fun s => few_then few_hash fun _ => few_then few_need fun _ => few_then few_set fun _ => few_pure
  | outside h ct y i j low high =>
    exact few_then few_get fun s => few_then (by cases y <;> exact few_hash) fun _ => few_then few_need fun _ => few_then few_set fun _ => few_down
  | hedge y n => exact few_then few_down fun _ => few_pure
  | refused c o =>
    refine few_then few_get fun s => ?_
    rcases s.links[c]? with _ | l
    exacts [few_fail, few_then few_need fun _ => few_map (few_mapM (fun _ => by exact few_down) _)]
  | start j data => exact fun s => (few_opening j data s).mono zero_le_one
  | reply c common private' =>
    refine few_then few_get fun s => ?_
    rcases s.links[c]? with _ | l
    exacts [few_fail, few_reply c common private']
  | abort c =>
    refine few_then few_get fun s => ?_
    rcases s.links[c]? with _ | l
    · exact few_fail
    refine few_then few_need fun _ => few_then few_modify fun _ => Few.bind (b := 0) (few_down le_rfl) (fun y => ?_) le_rfl
    cases y; exacts [few_fail, few_pure]
  | sign c data =>
    refine few_then few_get fun s => ?_
    rcases s.links[c]? with _ | l
    · exact few_fail
    dsimp only
    split
    swap; · exact few_fail
    refine few_then few_need fun _ => few_then few_down fun _ => few_then few_hash fun _ => few_ite few_down few_down fun y => ?_
    cases y <;> try exact few_fail
    exact few_then few_set fun _ s => (few_put _ _ s).mono zero_le_one
  | _ => exact few_fail

theorem costs_pays {p : Prog (Vault G) Vault.Reply β} {a b c P} (h : Count.Costs p a b c P) (h' : Pays rare p n Any) :
    Pays load p (c * 2040 + n * 23544) P := by
  induction p generalizing a b c n with
  | ret r => exact h
  | draw q g ih => exact fun r => ih r (h r) (h' r)
  | ask v g ih =>
    simp only [Count.Costs] at h
    have plain (e : load v = 0) {a b} (u : ∀ y, Count.Costs (g y) a b c P) : Pays load (.ask v g) (c * 2040 + n * 23544) P :=
      ⟨e ▸ Nat.zero_le _, fun r => (ih r (u r) (h'.2 r)).mono (by omega)⟩
    split_ifs at h with o
    · exact plain (by cases v <;> first | rfl | cases o) h.2
    rcases e : Count.named v with _ | m <;> rw [e] at h
    · exact plain (by cases v <;> first | rfl | cases e) h.2
    have w : load v ≤ 2040 + rare v * 23544 := by
      have := Count.partners_le h.1.1 m.party; obtain ⟨h1, -, h3, h4⟩ := h.1
      have := List.length_erase_le (l := m.task.partyList ++ m.task.receiverList) (a := m.party)
      cases v <;> cases e <;> simp only [load, rare] <;> omega
    have := h.2.1; have := h'.1
    exact ⟨by omega, fun r => (ih r (h.2.2 r) (h'.2 r)).mono (by omega)⟩
theorem answer_pays (ok : G.Ok) (x : ByteMove G) (o : ¬ ByteMove.isOra x) (s : Wires G) (i : Count.Inv s) :
    Pays load (Wires.answer k x s) 35784 fun r => Count.Inv r.2 := by
  refine costs_pays (n := 1) (Count.answer_six ok x o s i) ?_
  cases x <;> first | exact (o rfl).elim | (simp only [Wires.answer]; exact few_act _ s)

def Stocked {σ : Type} (M : ℕ) (μ : σ → ℕ) (s : ((ℕ × Wires G) × Unit) × σ) : Prop :=
  Count.Inv s.1.1.2 ∧ s.1.1.1 ≤ M ∧ μ s.2 ≤ 35784 * s.1.1.1
theorem Stocked.count {σ : Type} {M} {μ : σ → ℕ} {s} (h : Stocked (G := G) M μ s) : μ s.2 ≤ 35784 * M :=
  h.2.2.trans (Nat.mul_le_mul_left _ h.2.1)
theorem pays_below {Q Z : Type} {R : Q → Type} {V : Z → Type} {w : Q → ℕ} {p : Prog Q R β} {P} (h : Pays w p n P) :
    Pays (Sum.elim w fun _ => 0) (p.via fun y => (.ask (.inl y) .ret : Prog (Q ⊕ Z) (Two R V) (R y))) n P :=
  h.via fun _ => ⟨le_rfl, fun _ => trivial⟩
theorem stocked {I' Q' α' : Type} {R' : Q' → Type} {L : Layer (Party G → Bytes) (Beneath G) α I' R' α'} {M E δ b Y J S rα rI' rα' f start out next}
    (ok : G.Ok) (C : Upper E δ b Y (((wireL k M α).comp (vault true (Party G → Bytes) α)).comp L) J S rα rI' rα' f start out next) (μ : L.σ → ℕ)
    (h : ∀ i, Leaves (fun r => μ r.2 = 0) (L.first i)) (h' : ∀ x t, Leaves (fun r => μ r.2 ≤ μ t + gain x) (L.host x t)) :
    Upper E δ b Y (((wireL k M α).comp (vault true (Party G → Bytes) α)).comp L) J (fun j s t => S j s t ∧ Stocked M μ s)
      rα rI' rα' f start out next := by
  refine keeps C (fun i _ _ => Mask.leaves_bind (leaves_right (h i)) fun y e => ⟨nofun, Nat.zero_le _, e.le⟩) fun x s o ⟨a, b, c⟩ => ?_
  have W : Pays (Sum.elim load fun _ => 0) ((wireL k M α).host x s.1.1) (if s.1.1.1 < M then 35784 else 0)
      fun r => Count.Inv r.2.2 ∧ r.2.1 = if s.1.1.1 < M then s.1.1.1 + 1 else s.1.1.1 := by
    dsimp only [wireL, limited']
    rw [if_neg o]; split_ifs
    exacts [Pays.map ((pays_below (answer_pays ok x o _ a)).mono le_rfl fun _ g => ⟨g, rfl⟩), ⟨a, rfl⟩]
  refine leaves_mono (grows_comp (pays_comp (L' := vault true (Party G → Bytes) α) W
    fun y _ => Pays.map (T := Any) (pays_below (vault_pays y))) h') fun r ⟨⟨u, v⟩, w⟩ => ⟨u, ?_, ?_⟩
  all_goals
    dsimp only at v w
    split_ifs at v w <;> omega
theorem relay_counts {Z : Type} {V : Z → Type} {ν m o N d} {route : (z : Bool × (Fun ⊕ Place)) → Prog Z V (Programs.Even z.2)} (x) (t : ℕ × Programs.Shelf G) :
    Leaves (fun r => r.2.2.count ≤ t.2.count + gain x)
    ((limited' (split (Z' := Z) (V' := V) (Programs.marked (relay' k α) m) ν route) o N d).host x t) :=
  grows_limited (L := split (Programs.marked (relay' k α) m) ν route) (μ := Shelf.count)
    (fun x t => Mask.leaves_via (Mask.leaves_via (relay_grows k x t) _) _) x t
theorem relay_starts {Z : Type} {V : Z → Type} {ν m o N d} {route : (z : Bool × (Fun ⊕ Place)) → Prog Z V (Programs.Even z.2)} (i) :
    Leaves (fun r => r.2.2.count = 0)
    ((limited' (split (Z' := Z) (V' := V) (Programs.marked (relay' k α) m) ν route) o N d).first i) :=
  leaves_map (Mask.leaves_via (Mask.leaves_via (P := fun r : _ × Programs.Shelf G => r.2.count = 0) (leaves_all fun _ => rfl) _) _)
end MoulinHelped.Counted.Forgery.Room
