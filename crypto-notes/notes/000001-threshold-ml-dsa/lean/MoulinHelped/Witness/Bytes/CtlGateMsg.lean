import MoulinHelped.Witness.OnBytes.RunWalkAll
noncomputable section
namespace MoulinHelped.ByteMove.Run.Walk
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte
open MoulinHelped.Approvals (Path Does hashOf keyOf)
variable {σ : Type} {o : Oracles} {h : Bytes → Dig} {L : Low σ o h}

def GbBriefs (L : Low σ o h) : Prop := ∀ s x key y u r s', L.act (.sec (.commitHash x key y) u) s r s' → r.length = 192

theorem gb_calm_brief (hb : GbBriefs L) (x : ℕ) (key : Bool) (y : List Bytes) (u : (SecretCall.commitHash (G := Tri) x key y).kept = false) :
    Calm L 0 (down (.sec (.commitHash x key y) u)) fun r _ => r.length = 192 := fun w s _ => by
  obtain ⟨r, s', a, c, k, k', -⟩ := L.sec (.commitHash x key y) u s (fun e => by cases e)
  exact ⟨r, s', ⟨r, s', a, rfl, rfl⟩, c, ⟨by simpa [cost] using k, k'⟩, hb _ _ _ _ _ _ _ a⟩

theorem gb_flatten_len {ι : Type} {n : ℕ} : ∀ {l : List ι} {ys : List Bytes}, List.Forall₂ (fun _ y => y.length = n) l ys →
    ys.flatten.length = n * l.length
  | [], [], .nil => by simp
  | _ :: _, _ :: _, .cons e r => by rw [List.flatten_cons, List.length_append, e, gb_flatten_len r, List.length_cons]; ring

theorem gb_calm_octets (hb : GbBriefs L) (l : Link Tri) (hn : l.n = 0) (b : Message Tri) (R : List Sit) :
    Calm L 0 (l.entry b (.octets R)) fun x _ => x.length = 192 * l.seeds.length := by
  unfold Link.entry
  rw [hn]
  refine calm_map ((calm_mapM0 (V := fun _ (r : Bytes) _ => r.length = 192) (fun _ (a : Bytes) _ _ _ (v : a.length = 192) => v) _ fun p _ =>
    gb_calm_brief hb _ _ _ _).mono fun ys _ v _ _ => ?_)
  rw [gb_flatten_len v, List.length_zipIdx]

theorem gb_calm_message (hb : GbBriefs L) (l : Link Tri) (hn : l.n = 0) (R : List Sit) (hf : l.fields = [.nonces, .octets R])
    (hs : l.party ∈ l.task.partyList ++ l.task.receiverList) (b : Message Tri) :
    Calm L 0 (l.message b) fun y _ => y.take l.nonce.length = l.nonce ∧
      y.length = l.nonce.length + (if l.party ∈ R then 192 * l.seeds.length else 0) := by
  unfold Link.message
  rw [hf]
  have mono : ∀ (f : Field Tri) (x : Bytes) (N N' : ℕ → Prop), N ≤ N' →
      ((f = .nonces → x = l.nonce) ∧ (f = .octets R → x.length = 192 * l.seeds.length)) →
      ((f = .nonces → x = l.nonce) ∧ (f = .octets R → x.length = 192 * l.seeds.length)) := fun _ _ _ _ _ v => v
  by_cases hr : l.party ∈ R
  · have e : ([.nonces, .octets R] : List (Field Tri)).filter (fun f => decide (l.party ∈ f.senders l.task)) = [.nonces, .octets R] := by
      simp [Field.senders, hs, hr]
    rw [e]
    refine calm_map ((calm_mapM0 (V := fun f x _ => (f = .nonces → x = l.nonce) ∧ (f = .octets R → x.length = 192 * l.seeds.length))
      mono _ fun f m => ?_).mono fun ys _ v _ _ => ?_)
    · rcases (by simpa using m : f = .nonces ∨ f = .octets R) with rfl | rfl
      · exact calm_pure fun _ => ⟨fun _ => rfl, fun e => nomatch e⟩
      · exact calm_bind0 (gb_calm_octets hb l hn b R) fun x _ v => calm_pure fun _ _ => ⟨(fun e => nomatch e), fun _ => v⟩
    obtain ⟨y₁, y₂, rfl, v₁, v₂⟩ : ∃ y₁ y₂, ys = [y₁, y₂] ∧ y₁ = l.nonce ∧ y₂.length = 192 * l.seeds.length := by
      rcases v with _ | ⟨a₁, _ | ⟨a₂, _ | _⟩⟩
      exact ⟨_, _, rfl, a₁.1 rfl, a₂.2 rfl⟩
    subst v₁
    simp [hr, v₂]
  · have e : ([.nonces, .octets R] : List (Field Tri)).filter (fun f => decide (l.party ∈ f.senders l.task)) = [.nonces] := by
      simp [Field.senders, hs, hr]
    rw [e]
    refine calm_map ((calm_mapM0 (V := fun f x _ => (f = .nonces → x = l.nonce) ∧ (f = .octets R → x.length = 192 * l.seeds.length))
      mono _ fun f m => ?_).mono fun ys _ v _ _ => ?_)
    · obtain rfl : f = .nonces := by simpa using m
      exact calm_pure fun _ => ⟨fun _ => rfl, fun e => nomatch e⟩
    obtain ⟨y₁, rfl, v₁⟩ : ∃ y₁, ys = [y₁] ∧ y₁ = l.nonce := by
      rcases v with _ | ⟨a₁, _ | _⟩
      exact ⟨_, rfl, a₁.1 rfl⟩
    subst v₁
    simp [hr]

variable {w : Wires Tri} {s : σ}

theorem gb_can_put (hb : GbBriefs L) {P : Bytes → Wires Tri → σ → Prop} (l : Link Tri) (c : ℕ) (b : Message Tri) (hn : l.n = 0)
    (R : List Sit) (hf : l.fields = [.nonces, .octets R]) (hs : l.party ∈ l.task.partyList ++ l.task.receiverList)
    (go : ∀ y op s₁, L.core s₁ = L.core s → L.Keeps 0 s s₁ → (Goes l → op = true) →
      (y.take l.nonce.length = l.nonce ∧ y.length = l.nonce.length + (if l.party ∈ R then 192 * l.seeds.length else 0)) →
      P y { w with links := w.links.set c { l with last := b, isOpen := op } } s₁) : Can L (l.put c (.sent b)) w s P :=
  can_modify ((gb_calm_message hb l hn R hf hs b).can fun y s₁ a k v => go y _ s₁ a k (fun g => by
    rw [Bool.not_eq_true', List.any_eq_false]
    intro f m
    cases f <;> simp [g.1, g.2.2.1, g.2.2.2.1]
    · exact g.2.2.2.2
    · exact fun h => absurd (g.2.1 _ _ _ _ _ m) h) v)

open MoulinHelped.Linking.Keep (openRest short_parts) in
theorem gb_rest (hb : GbBriefs L) {j parts t keys b z} (S : Shape t)
    (tg : ((at' t 0).filter (j ∈ ·.senders t)).flatMap (·.targets t j) = if t.attempts = 0 then t.partyList.erase j else [])
    (tr : t.attempts ≠ 0) (R : List Sit) (hf : t.rounds.getD 0 [] = [.nonces, .octets R]) (hR : ∀ i, i ∈ R ↔ i ∈ t.rounders)
    (hs : j ∈ t.partyList ++ t.receiverList) (d : Does o (.start j t) (L.core s) (.sent b) z) :
    Can L (openRest kit w j parts t keys) w s fun y w' s' => Begun L w s j parts t b z y w' s' ∧
      ∃ l, w'.links = w.links ++ [l] ∧ y.take 64 = l.nonce ∧ y.length = 64 + (if j ∈ t.rounders then 192 * l.seeds.length else 0) := by
  unfold openRest
  obtain ⟨s₁, a₁, c₁, r₁, n₁⟩ := L.start _ _ _ _ _ d
  refine can_down (L.count s) (can_down a₁ ?_)
  refine can_calm0 (calm_sec' _ _) fun _ s₂ c₂ k₂ _ => ?_
  erw [tg]
  rw [if_neg tr]
  refine can_calm (calm_mapM (n := 1) (V := fun i (x : Sit × Bytes × ℕ) _ => x.1 = i ∧ x.2.1.length = 1568) (fun _ _ _ _ _ => id) _
    fun i m => by simp at m) (by simp) fun sent s₃ c₃ k₃ v => ?_
  have e0 : (List.length ([] : List Sit) * 1) = 0 := rfl
  rw [e0] at k₃
  obtain ⟨ν, s₅, a₅, c₅, k₅, l₅, f₅⟩ : ∃ ν s₅, L.act (.sec .nonce) s₃ ν s₅ ∧ L.core s₅ = L.core s₃ ∧ L.Keeps 0 s₃ s₅ ∧ ν.length = 64 ∧
      (L.picks ∧ w.links.length < 256 → ν ∉ w.links.map (·.nonce)) := by
    by_cases p : L.picks ∧ w.links.length < 256
    · obtain ⟨ν, s₅, a, b, c, d, e, f⟩ := L.fresh p.1 s₃ (w.links.map (·.nonce)) (by simpa using p.2)
      exact ⟨ν, s₅, a, b, ⟨c.ge, d⟩, e, fun _ => f⟩
    · obtain ⟨ν, s₅, a, b, c, d, e⟩ := L.sec .nonce rfl s₃ (by simp)
      exact ⟨ν, s₅, a, b, ⟨by simpa using c, d⟩, e, fun q => (p q).elim⟩
  dsimp only
  rw [if_neg tr]
  refine can_down a₅ (can_calm0 (calm_mapM0 (V := fun _ x N => N x) (fun _ _ _ _ a v => a _ v) _ fun _ _ => calm_sec .seed rfl)
    fun seeds s₆ c₆ k₆ v₆ => can_modify (gb_can_put hb _ _ b rfl R (by simp [Link.fields]; simpa using hf) hs fun y op s₇ c₇ k₇ g yb => ?_))
  refine ⟨⟨_, congrArg (fun x => { w with links := x }) (set_last ..), c₇.trans (c₆.trans (c₅.trans (c₃.trans (c₂.trans c₁)))), ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, g ⟨rfl, fun _ _ _ _ _ m => ?_, rfl, by rcases t with _ | _ | _ <;> first | rfl | exact absurd rfl tr, fun h => by simp at h⟩, l₅,
    fun p p' l' m q => f₅ ⟨p, p'⟩ (List.mem_map.2 ⟨l', m, q⟩), fun z i ne => ?_,
    by simpa [Task.candidates, Task.audits, S.plain, two_mul] using v₆.length_eq.symm, fun x m => ?_, rfl⟩, _, set_last .., ?_⟩
  · have := ((((show L.Keeps 0 s s₁ from ⟨r₁.ge, n₁⟩).trans k₂).trans k₃).trans k₅).trans (k₆.trans k₇)
    simpa [tr] using this
  · rw [S.echo 0 _ _ _ _ _ m, S.olds]; simp
  · exact (tr z).elim
  · obtain ⟨n, u, rfl⟩ := List.getElem_of_mem m
    exact k₇.2 _ (v₆.get (v₆.length_eq ▸ u) u)
  · obtain ⟨y1, y2⟩ := yb
    refine ⟨by simpa [l₅] using y1, ?_⟩
    rw [y2]
    simp [l₅, hR]
end MoulinHelped.ByteMove.Run.Walk
