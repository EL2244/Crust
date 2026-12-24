import MoulinMajority.Proof.Approvals.GateBase
import MoulinMajority.Proof.ByteCountWire
import MoulinMajority.Witness.Bytes.RunPairs
import MoulinMajority.Witness.OnBytes.RunBytesLap
open MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.ByteMove.Wit
open Common (Layer Game Nothing)

theorem kl_read_length (s : Stream) (a n : ℕ) : (s.read a n).length = n := by simp [Stream.read]

section
variable {G : Setup} (k : Kit G)
theorem kl_safe_tag (n : ℕ) (y : List Bytes) (s : Safe G) :
    Leaves (fun r : Bytes × Safe G => r.1.length = 32) (s.answer k true (.tag n y)) :=
  pr_leaves_map (pr_leaves_all (fun _ => kl_read_length _ _ _) _)
theorem kl_lows_tag (n : ℕ) (y : List Bytes) (s : (Lows k).σ) :
    Leaves (fun r : Bytes × (Lows k).σ => r.1.length = 32) ((Lows k).host (.tag n y) s) :=
  pr_leaves_map (pr_leaves_serve (P := fun r : Bytes × Safe G => r.1.length = 32) (kl_safe_tag k n y s.1) _ s.2)

theorem kl_handler_tag {tab : (z : LZ k) → LV k z} (n : ℕ) (y : List Bytes) (hu : (SecretCall.tag n y : SecretCall G).kept = false)
    (m : (Mid G).σ × (Lows k).σ) :
    PrAt tab (fun r : Bytes × (Mid G).σ × (Lows k).σ => r.1.length = 32) (Hop.raise (handler k (.sec (.tag n y) hu) m)) := by
  exact pr_raise (pr_map (pr_bind (pr_mono (pr_right (pr_of_leaves (kl_lows_tag k n y m.2))) fun r e => e)))
end

variable {tab : ByteMove.Wit.Tab ByteMove.Run.kit} {o : Oracles} {h : Bytes → Dig}
  {Lo : ByteMove.Run.Low ByteMove.Run.Below o h} {α β : Type}

theorem kl_act_tag (u : ByteMove.Run.OnBytes.Sound tab Lo) {n : ℕ} {y : List Bytes}
    {hu : (SecretCall.tag n y : SecretCall ByteMove.Run.Tri).kept = false} {m : ByteMove.Run.Below} {r : Bytes} {m' : ByteMove.Run.Below}
    (a : Lo.act (.sec (.tag n y) hu) m r m') : r.length = 32 :=
  pr_support (kl_handler_tag ByteMove.Run.kit n y hu m) _ (u _ _ _ _ a)

variable (Lo) in
def KlAll (p : W ByteMove.Run.Tri β) (P : Wires ByteMove.Run.Tri → β → Wires ByteMove.Run.Tri → Prop) : Prop :=
  ∀ w m b w' m', Approvals.Path Lo.act (p w) m (some b, w') m' → P w b w'

theorem kl_all_bind' {p : W ByteMove.Run.Tri α} {f : α → W ByteMove.Run.Tri β}
    {P₁ : Wires ByteMove.Run.Tri → α → Wires ByteMove.Run.Tri → Prop}
    {P₂ : α → Wires ByteMove.Run.Tri → β → Wires ByteMove.Run.Tri → Prop} (u : KlAll Lo p P₁) (v : ∀ a, KlAll Lo (f a) (P₂ a)) :
    KlAll Lo (p >>= f) fun w b w' => ∃ a w₁, P₁ w a w₁ ∧ P₂ a w₁ b w' := by
  intro w m b w' m' hp
  rw [Byte.wc_bind_eq] at hp
  obtain ⟨⟨r, w₁⟩, m₁, p1, p2⟩ := path_bind.1 hp
  rcases r with _ | a
  · obtain ⟨e, -⟩ := p2; cases e
  · exact ⟨a, w₁, u w m a w₁ m₁ p1, v a w₁ m₁ b w' m' p2⟩
theorem kl_all_mono {p : W ByteMove.Run.Tri β} {P P' : Wires ByteMove.Run.Tri → β → Wires ByteMove.Run.Tri → Prop}
    (u : KlAll Lo p P) (v : ∀ w b w', P w b w' → P' w b w') : KlAll Lo p P' := fun w m b w' m' hp => v _ _ _ (u w m b w' m' hp)
theorem kl_all_pure (b : β) : KlAll Lo (pure b) fun w b' w' => b' = b ∧ w' = w := by
  rintro w m b' w' m' ⟨e, -⟩
  cases e
  exact ⟨rfl, rfl⟩
theorem kl_all_map {p : W ByteMove.Run.Tri α} {f : α → β} {P : Wires ByteMove.Run.Tri → α → Wires ByteMove.Run.Tri → Prop}
    (u : KlAll Lo p P) : KlAll Lo (f <$> p) fun w b w' => ∃ a, P w a w' ∧ b = f a := by
  rw [← bind_pure_comp]
  exact kl_all_mono (kl_all_bind' u fun a => kl_all_pure (f a)) fun w b w' ⟨a, w₁, pa, e, e'⟩ => ⟨a, e' ▸ pa, e⟩
theorem kl_all_tag (u : ByteMove.Run.OnBytes.Sound tab Lo) (n : ℕ) (y : List Bytes)
    (hu : (SecretCall.tag n y : SecretCall ByteMove.Run.Tri).kept = false) :
    KlAll Lo (down (.sec (.tag n y) hu)) fun w r w' => r.length = 32 ∧ w' = w := by
  rintro w m r w' m' ⟨r', m₁, a, e, e'⟩
  cases e
  exact ⟨kl_act_tag u a, rfl⟩
theorem kl_all_tags (u : ByteMove.Run.OnBytes.Sound tab Lo) {ι : Type} (f : ι → ℕ) (y : ι → List Bytes)
    (hu : ∀ i, (SecretCall.tag (f i) (y i) : SecretCall ByteMove.Run.Tri).kept = false) :
    ∀ js : List ι, KlAll Lo (js.mapM fun i => down (.sec (.tag (f i) (y i)) (hu i))) fun w rs w' => rs.flatten.length = 32 * js.length ∧ w' = w
  | [] => by
    rw [List.mapM_nil]
    exact kl_all_mono (kl_all_pure _) fun w b w' ⟨e, e'⟩ => ⟨by rw [e]; rfl, e'⟩
  | i :: js => by
    rw [List.mapM_cons]
    refine kl_all_mono (kl_all_bind' (kl_all_tag u _ _ _) fun a => kl_all_bind' (kl_all_tags u f y hu js) fun bs => kl_all_pure (a :: bs)) ?_
    rintro w b w' ⟨a, w₁, ⟨la, rfl⟩, bs, w₂, ⟨lb, rfl⟩, rfl, rfl⟩
    refine ⟨?_, rfl⟩
    rw [List.flatten_cons, List.length_append, la, lb, List.length_cons]
    ring

theorem kl_all_true {p : W ByteMove.Run.Tri β} : KlAll Lo p fun _ _ _ => True := fun _ _ _ _ _ _ => trivial

theorem kl_all_message (u : ByteMove.Run.OnBytes.Sound tab Lo) {L : Link ByteMove.Run.Tri} (b : Message ByteMove.Run.Tri)
    (hf : L.fields = [.echo "stored" L.task.partyList L.task.partyList]) (hs : L.party ∈ L.task.partyList) (h3 : L.task.partyList.length = 3) :
    KlAll Lo (L.message b) fun _ y _ => 64 ≤ y.length := by
  simp only [Link.message, hf, List.filter_cons, List.filter_nil, Field.senders, hs, decide_true, if_true, List.mapM_cons,
    List.mapM_nil]
  refine kl_all_mono (kl_all_map (kl_all_bind' (kl_all_bind' kl_all_true fun x => kl_all_map (kl_all_tags u (fun j => L.keys j)
    (fun j => L.tagged "stored" L.party j x) (fun _ => rfl) _)) fun a => kl_all_bind' (kl_all_pure []) fun _ => kl_all_pure _)) ?_
  rintro w y w' ⟨ys, ⟨a, w₁, ⟨x, w₀, -, rs, ⟨hl, -⟩, rfl⟩, bs, w₂, ⟨rfl, -⟩, rfl, -⟩, rfl⟩
  have e : (Field.targets L.task L.party (Field.echo "stored" L.task.partyList L.task.partyList)).length = 2 := by
    show (L.task.partyList.erase L.party).length = 2
    rw [List.length_erase_of_mem hs, h3]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append, hl, e]
  omega

theorem kl_all_modify (f : Wires ByteMove.Run.Tri → Wires ByteMove.Run.Tri) :
    KlAll Lo (modify f : W ByteMove.Run.Tri Unit) fun w _ w' => w' = f w := by
  rintro w m b w' m' ⟨e, -⟩
  cases e
  rfl

theorem kl_all_put (u : ByteMove.Run.OnBytes.Sound tab Lo) {L : Link ByteMove.Run.Tri} (c : ℕ) (said : Response ByteMove.Run.Tri)
    (hf : L.fields = [.echo "stored" L.task.partyList L.task.partyList]) (hs : L.party ∈ L.task.partyList) (h3 : L.task.partyList.length = 3) :
    KlAll Lo (L.put c said) fun _ y w' => (∃ l', w'.links[c]? = some l' ∧ l'.isOpen) → 64 ≤ y.length := by
  have closed (x : Response ByteMove.Run.Tri) (r : Bytes) :
      KlAll Lo (modify (fun s => { s with links := s.links.set c { L with isOpen := false } }) >>= fun _ => pure r)
        fun _ y w' => (∃ l', w'.links[c]? = some l' ∧ l'.isOpen) → 64 ≤ y.length := by
    refine kl_all_mono (kl_all_bind' (kl_all_modify _) fun _ => kl_all_pure r) ?_
    rintro w y w' ⟨-, w₁, rfl, rfl, rfl⟩ ⟨l', hl', op⟩
    have key : l' = { L with isOpen := false } := by
      by_cases hc : c < w.links.length
      · rw [List.getElem?_set_self hc] at hl'; exact (Option.some.inj hl').symm
      · rw [List.set_eq_of_length_le (Nat.le_of_not_lt hc), List.getElem?_eq_none (Nat.le_of_not_lt hc)] at hl'; cases hl'
    rw [key] at op
    cases op
  cases said with
  | sent b =>
    refine kl_all_mono (kl_all_bind' (kl_all_modify _) fun _ => kl_all_message u b hf hs h3) ?_
    rintro w y w' ⟨-, w₁, -, hy⟩ -
    exact hy
  | quiet => exact closed .quiet []
  | complaint j => exact closed (.complaint j) _
  | disclosed keys dith => exact closed (.disclosed keys dith) []
end MoulinMajority.OnBytes.Witness
