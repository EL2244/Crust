import MoulinHelped.Proof.Approvals.WireSmall
import MoulinHelped.Proof.CallWireParts
import MoulinHelped.Proof.LinkActRest
open MoulinHelped.ByteBlame
noncomputable section
namespace MoulinHelped.Approvals.Wit.Pass
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Approvals.Wire
open MoulinHelped.Linking.Keep (openRest seatsOf)
open MoulinHelped.ByteBlame.Road (reply_eq testing viewing auditing stepping primed after')
variable {G : Setup} {k : Kit G} {o : Oracles} {h : Bytes → Dig} {s s₀ : Wires G} {z : GameState G} {c : ℕ} {l : Link G} {x : Cut G} {common : Bytes}

def Gained (c : ℕ) (s : Wires G) (z : GameState G) (s' : Wires G) (z' : GameState G) : Prop := s'.stored = s.stored ∨ (pubs z).length < (pubs z').length ∧
  ∃ l' y keys, s'.links[c]? = some l' ∧ (pubs z').head? = some y ∧ s'.stored = (l'.party, l'.digest, y.2, keys) :: s.stored
theorem gain_stepping {t bad m a l₁} (lt : c < s₀.links.length) (e : s₀.stored = s.stored) :
    Wire.Wp o h (stepping t c x s common bad m l₁ a) s₀ z fun _ => Gained c s z := by
  unfold stepping
  dsimp only
  generalize l₁.common x s a common = r
  generalize primed x s common l₁ a = l₀
  have owing : Wire.Still o h True (l₀.owing (marked m r)) fun _ => True := by
    unfold Link.owing; split_ifs
    exacts [still_bind (still_hash _ _) fun _ _ => still_map (still_down fun _ _ _ e => ⟨e, trivial⟩),
      still_pure trivial, still_map (still_down fun _ _ _ e => ⟨e, trivial⟩), still_pure trivial]
  refine wp_then owing (fun n => (n trivial).elim) fun l₂ _ => ?_
  unfold Road.stepped
  refine wp_down ?_
  rintro before z₁ ⟨-, b₂, rfl⟩
  refine wp_down fun y z' _ => wp_down ?_
  rintro now z₂ ⟨-, n₂, rfl⟩
  have y₅ : (after' t l₂ r before.1 now.1).party = l₂.party ∧ (after' t l₂ r before.1 now.1).digest = l₂.digest := by
    unfold after'; dsimp only; constructor <;> split_ifs <;> rfl
  generalize after' t l₂ r before.1 now.1 = L at y₅ ⊢
  by_cases g : before.2.length < now.2.length
  · rw [if_pos g]
    refine wp_modify (wp_put (U := fun _ => True) _ _ _ (fun _ _ => still_message _ _) fun _ b op _ _ _ => .inr ⟨by rwa [b₂, n₂] at g, ?_⟩)
    have : now.2 = pubs z₂ := n₂
    rcases v : now.2 with _ | ⟨y₀, rest⟩
    · simp [v] at g
    · exact ⟨_, y₀, l₂.keys, List.getElem?_set_self lt, by rw [← this, v]; rfl, by simp [y₅.1, y₅.2, e]⟩
  · rw [if_neg g]
    exact wp_put (U := fun _ => True) _ _ _ (fun _ _ => still_message _ _) fun _ b op _ _ _ => .inl e
theorem gain_testing (lt : c < s₀.links.length) (e : s₀.stored = s.stored) : Wire.Wp o h (Road.testing k c x s common l) s₀ z fun _ => Gained c s z := by
  have audit {bad m rid l₁} : Wire.Wp o h (auditing l.task c x s common bad m rid l₁) s₀ z fun _ => Gained c s z := by
    unfold auditing
    by_cases g : l₁.n = 3 ∧ l.task.attempts ≠ 0
    · rw [if_pos g]; exact wp_then (sure := True) still_sec' (fun n => (n trivial).elim) fun _ _ => gain_stepping lt e
    · rw [if_neg g]; exact gain_stepping lt e
  have view {bad rid} : Wire.Wp o h (viewing k c x s common bad l rid) s₀ z fun _ => Gained c s z := by
    have facts : Wire.Still o h True (l.facts x s common) fun _ => True := by
      unfold Link.facts; split_ifs
      exacts [still_map (still_down fun _ _ _ e => ⟨e, trivial⟩), still_pure trivial, still_pure trivial]
    unfold viewing
    refine wp_then facts (fun n => (n trivial).elim) fun m _ => ?_
    unfold Road.sealing
    refine wp_then (sure := True) (still_hash _ _) (fun n => (n trivial).elim) fun dg v => ?_
    dsimp only
    by_cases n : l.n + 1 = 1
    · rw [if_pos n]
      refine wp_then (still_keyed _ _ _ _) (fun _ => .inl e) ?_
      rintro _ ⟨keys, runs, apart, rfl⟩
      exact audit
    · rw [if_neg n]; exact audit
  unfold Road.testing
  refine wp_then (sure := True) (still_spoiled _ _) (fun n => (n trivial).elim) fun bad _ => ?_
  by_cases n : l.n = 0
  · rw [if_pos n]; exact wp_then (sure := True) (still_hash _ _) (fun n => (n trivial).elim) fun rid v => view
  · rw [if_neg n]; exact view
theorem gain_reply (c common private') : Wire.Wp o h (MoulinHelped.act k (.reply c common private')) s z fun _ => Gained c s z := by
  refine Wire.wp_get ?_
  split
  swap; · exact wp_fail (.inl rfl)
  rename_i l m
  rw [reply_eq]
  by_cases op : l.isOpen = true
  swap; · exact Wire.wp_get (Wire.wp_need (.inl rfl) fun v => (op v).elim)
  refine Wire.wp_get ?_
  rw [show need' (G := G) (l.isOpen = true) = pure () from if_pos op]
  show Wire.Wp o h ((l.cut common private').elim failure _) { s with links := s.links.set c { l with isOpen := false } } z _
  rcases cut : l.cut common private' with _ | x
  · exact wp_fail (.inl rfl)
  have test := gain_testing (k := k) (o := o) (h := h) (z := z) (l := l) (x := x) (common := common) (s := s) (c := c)
    (s₀ := { s with links := s.links.set c { l with isOpen := false } }) (by simpa using (List.getElem?_eq_some_iff.1 m).1) rfl
  dsimp only [Option.elim]
  rcases x.listed l.party with _ | y
  exacts [test, wp_then (sure := True) (still_entry _ _ _) (fun n => (n trivial).elim) fun _ _ => Wire.wp_need (.inl rfl) fun _ => test]

def Begun (j : Party G) (s : Wires G) (r : Option Bytes) (s' : Wires G) : Prop := s'.stored = s.stored ∧ (r.isSome → ∃ l, s'.links = s.links ++ [l] ∧
  ∀ S key K, l.task = .batch S key K → ∃ x ∈ s.stored, (j ∈ S → x.1 = j) ∧ x.2.1 = l.parts.getD 5 [] ∧ x.2.2.1 = key)
theorem begun_rest {j parts t keys} (u : ∀ S key K, t = .batch S key K → ∃ x ∈ s.stored, (j ∈ S → x.1 = j) ∧ x.2.1 = parts.getD 5 [] ∧ x.2.2.1 = key) :
    Wire.Wp o h (openRest k s j parts t keys) s z fun r s' _ => Begun j s r s' := by
  unfold openRest
  have no : Begun j s none s := ⟨rfl, by simp⟩
  refine wp_down ?_
  rintro c z₁ ⟨rfl, rfl⟩
  refine wp_down fun said z' d => ?_
  split
  swap; · exact wp_fail no
  rename_i b
  refine wp_then (sure := True) still_sec' (fun n => (n trivial).elim) fun _ _ => ?_
  refine wp_then (sure := False) (still_mapM' (fun _ => still_bind (still_need _) fun _ _ => still_bind still_sec' fun y _ => ?_) _)
    (fun _ => no) fun sent _ => ?_
  · split
    exacts [still_pure trivial, still_fail]
  have tail : ∀ nonce seeds f, Wire.Wp o h (modify (fun s : Wires G => { s with links := s.links ++
      [{ party := j, task := t, parts := parts, runBelow := .inl z₁.1.runs.length, first := z₁.1.runs.length, keys := keys, nonce := nonce,
         seeds := seeds, sent := f }] }) >>= fun _ => Link.put
        { party := j, task := t, parts := parts, runBelow := .inl z₁.1.runs.length, first := z₁.1.runs.length, keys := keys, nonce := nonce,
          seeds := seeds, sent := f } s.links.length (.sent b)) s z' fun r s' _ => Begun j s r s' := fun nonce seeds f =>
    Wire.wp_modify (wp_put (U := fun _ => True) _ _ _ (fun _ _ => still_message _ _) fun y' b op _ _ _ => ⟨rfl, fun _ => ⟨_, set_last .., u⟩⟩)
  dsimp only
  split_ifs
  all_goals first
    | exact wp_then (sure := True) still_sec' (fun n => (n trivial).elim) fun _ _ => wp_then (sure := True) still_sec' (fun n => (n trivial).elim)
        fun _ _ => wp_then (sure := True) (still_mapM' (fun _ => still_sec') _) (fun n => (n trivial).elim) fun _ _ => tail _ _ _
    | exact wp_then (sure := True) still_sec' (fun n => (n trivial).elim)
        fun _ _ => wp_then (sure := True) (still_mapM' (fun _ => still_sec') _) (fun n => (n trivial).elim) fun _ _ => tail _ _ _
theorem begun_start (j data) : Wire.Wp o h (MoulinHelped.act k (.start j data)) s z fun r s' _ => Begun j s r s' := by
  have no : Begun j s none s := ⟨rfl, by simp⟩
  show Wire.Wp o h (startRun k j data) s z _
  unfold startRun
  refine Wire.wp_get ?_
  split
  swap; · exact wp_fail no
  rename_i version kind K roster seats name more e
  dsimp only
  split
  swap; · exact wp_fail no
  rename_i ρ hρ
  split
  · exact Wire.wp_need no fun _ => Wire.wp_need no fun _ => begun_rest fun _ _ _ u => by cases u
  · rename_i y x e1 e0
    refine wp_then (sure := True) (still_keyHash _) (fun n => (n trivial).elim) fun _ _ => ?_
    refine Wire.wp_need no fun _ => Wire.wp_need no fun _ => begun_rest fun _ _ _ u => ?_
    cases u
    have p := List.find?_some e0; simp only [decide_eq_true_eq] at p
    exact ⟨x, List.mem_of_find?_eq_some e0, p.2.2, p.1, rfl⟩
  · rename_i slots w y x e1 e0
    refine wp_then (sure := True) (still_keyHash _) (fun n => (n trivial).elim) fun _ _ => ?_
    refine Wire.wp_need no fun _ => Wire.wp_need no fun _ => begun_rest fun _ _ _ u => ?_
    cases u
    have p := List.find?_some e0; simp only [decide_eq_true_eq] at p
    exact ⟨x, List.mem_of_find?_eq_some e0, p.2.2, p.1, rfl⟩
  · split
    swap; · exact Wire.wp_bind (wp_fail no)
    refine wp_then (sure := True) (still_keyHash _) (fun n => (n trivial).elim) fun _ _ => ?_
    exact Wire.wp_need no fun _ => Wire.wp_need no fun _ => begun_rest fun _ _ _ u => by cases u
  · exact Wire.wp_bind (wp_fail no)
theorem same_roster (ρ data) : Wire.Wp o h (MoulinHelped.act k (.committee ρ data)) s z fun _ s' _ => s'.stored = s.stored :=
  Wire.wp_get (wp_then (sure := True) (still_hash _ _) (fun n => (n trivial).elim) fun _ _ =>
    Wire.wp_need rfl fun _ => Wire.wp_set (Wire.wp_pure rfl))
theorem same_outside (j ct y a b lo hi) : Wire.Wp o h (MoulinHelped.act k (.outside j ct y a b lo hi)) s z fun _ s' _ => s'.stored = s.stored := by
  refine Wire.wp_get (wp_then (sure := True) (U := fun _ => True) ?_ (fun n => (n trivial).elim) fun x _ => ?_)
  · cases y <;> exact (still_hash _ _).mono fun _ _ => trivial
  exact Wire.wp_need rfl fun u => Wire.wp_set (wp_still (sure := True) still_sec' (fun n => (n trivial).elim) fun _ _ => rfl)
theorem same_hedge (y n) : Wire.Wp o h (MoulinHelped.act k (.hedge y n)) s z fun _ s' _ => s'.stored = s.stored :=
  wp_then (sure := True) still_sec' (fun n => (n trivial).elim) fun _ _ => Wire.wp_pure rfl
theorem same_refused (c j) : Wire.Wp o h (MoulinHelped.act k (.refused c j)) s z fun _ s' _ => s'.stored = s.stored := by
  refine Wire.wp_get ?_
  split
  swap; · exact wp_fail rfl
  exact Wire.wp_need rfl fun _ => wp_still (sure := True) (U := fun _ => True) (still_map (still_mapM' (fun _ => by exact still_sec') _))
    (fun n => (n trivial).elim) fun _ _ => rfl
theorem same_stop (c) : Wire.Wp o h (MoulinHelped.act k (.abort c)) s z fun _ s' _ => s'.stored = s.stored := by
  refine Wire.wp_get ?_
  split
  swap; · exact wp_fail rfl
  refine Wire.wp_need rfl fun _ => Wire.wp_modify (wp_down fun y z' a => ?_)
  split
  exacts [Wire.wp_pure rfl, wp_fail rfl]
theorem same_wave (c data) : Wire.Wp o h (MoulinHelped.act k (.sign c data)) s z fun _ s' _ => s'.stored = s.stored := by
  refine Wire.wp_get ?_
  split
  swap; · exact wp_fail rfl
  split
  swap; · exact wp_fail rfl
  refine Wire.wp_need rfl fun _ => wp_down fun _ _ _ => wp_then (sure := True) (still_hash _ _) (fun n => (n trivial).elim) fun dg _ => ?_
  split_ifs
  all_goals refine wp_down fun said z' d => ?_
  all_goals dsimp only
  all_goals split
  all_goals first
    | exact wp_fail rfl
    | exact Wire.wp_set (wp_put (U := fun _ => True) _ _ _ (fun _ _ => still_message _ _) fun _ _ _ _ _ _ => rfl)
end MoulinHelped.Approvals.Wit.Pass
