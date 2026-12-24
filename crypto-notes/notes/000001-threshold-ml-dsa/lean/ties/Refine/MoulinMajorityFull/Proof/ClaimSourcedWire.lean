import Refine.MoulinMajorityFull.Proof.ClaimKeepsOraFn
import Refine.MoulinMajorityFull.Proof.ClaimSourcedSafe
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β ι : Type}

def VOk (H : List (Bytes × ℕ)) (v : Vault G) : Prop := ∀ x h, v = .sec x h → SecOk H x
def RealOk (H : List (Bytes × ℕ)) (r : ByteMove G) : Prop :=
  (∀ f, r = .fn f → isSource (.inr f) = false) ∧ ∀ y n, r = .hedge y n → (y, n) ∈ H
def WO (H : List (Bytes × ℕ)) (p : W G β) : Prop := ∀ s, AsksOnly (VOk H) (p s)

section
variable {H : List (Bytes × ℕ)}
theorem vok_plain {v : Vault G} (h : ∀ x hx, v ≠ .sec x hx) : VOk H v := fun x hx e => (h x hx e).elim
theorem vok_sec {x : SecretCall G} {hx : x.kept = false} (a : ∀ f, x ≠ .ask f) (b : ∀ y n, x ≠ .hedge y n) : VOk H (.sec x hx) := by
  intro x' hx' e
  cases e
  exact ⟨fun f e => (a f e).elim, fun y n e => (b y n e).elim⟩
theorem wo_pure {x : β} : WO H (pure x : W G β) := fun _ => trivial
theorem wo_fail : WO H (failure : W G β) := fun _ => trivial
theorem wo_then {p : W G α} {f : α → W G β} (h : WO H p) (u : ∀ x, WO H (f x)) : WO H (p >>= f) := by
  intro s
  refine asksOnly_bind (p s) _ (h s) fun r => ?_
  rcases r with ⟨_ | x, s'⟩
  exacts [trivial, u x s']
theorem wo_map {p : W G α} {f : α → β} (h : WO H p) : WO H (f <$> p) := wo_then (f := fun x => pure (f x)) h fun _ => wo_pure
theorem wo_get {f : Wires G → W G β} (h : ∀ s, WO H (f s)) : WO H (get >>= f) := fun s => h s s
theorem wo_set {s' : Wires G} {f : Unit → W G β} (h : WO H (f ())) : WO H (set s' >>= f) := fun _ => h s'
theorem wo_modify {u : Wires G → Wires G} {f : Unit → W G β} (h : WO H (f ())) : WO H (modify u >>= f) := fun s => h (u s)
theorem wo_need {p : Prop} {f : Unit → W G β} (h : WO H (f ())) : WO H (need' p >>= f) := by
  unfold need'; split_ifs
  exacts [h, wo_fail]
theorem wo_ite' {p q : W G α} {f : α → W G β} {c : Prop} [Decidable c] (hp : WO H p) (hq : WO H q) (u : ∀ x, WO H (f x)) :
    WO H (if c then p >>= f else q >>= f) := by
  split_ifs
  exacts [wo_then hp u, wo_then hq u]
theorem wo_down {x : Vault G} (h : VOk H x) : WO H (MoulinMajority.down x) := fun _ => ⟨h, fun _ => trivial⟩
theorem wo_hash (w : String) (p : List Bytes) : WO H (Hash w p : W G Bytes) :=
  wo_down (vok_sec (fun _ e => by cases e) fun _ _ e => by cases e)
theorem wo_mapM {f : ι → W G α} (L : List ι) (h : ∀ i, WO H (f i)) : WO H (L.mapM f) := by
  induction L with
  | nil => exact wo_pure
  | cons i L ih => rw [List.mapM_cons]; exact wo_then (h i) fun _ => wo_then ih fun _ => wo_pure
theorem wo_filterM {f : ι → W G Bool} (L : List ι) (h : ∀ i, WO H (f i)) : WO H (L.filterM f) := by
  suffices u : ∀ (L acc : List ι), WO H (List.filterAuxM f L acc) by
    unfold List.filterM; exact wo_then (u L []) fun _ => wo_pure
  intro L; induction L with
  | nil => exact fun _ => wo_pure
  | cons i L ih => exact fun acc => wo_then (h i) fun _ => ih _
end

section
variable {H : List (Bytes × ℕ)} {k : Kit G} {l : Link G}
theorem vok_audit (rid w : Bytes) : VOk (G := G) H (.sec (.ask (.g (label "audit") (encode [rid, w])))) := by
  intro x hx e
  cases e
  refine ⟨fun f e => ?_, fun _ _ e => by cases e⟩
  cases e
  simp only [isSource, decide_eq_false_iff_not]
  decide +kernel
theorem wo_entry (b : Message G) (f : MoulinMajority.Field G) : WO H (l.entry b f) := by
  unfold Link.entry
  split <;> try exact wo_pure
  split
  · exact wo_map (wo_mapM _ fun _ => wo_down (vok_sec (fun _ e => by cases e) fun _ _ e => by cases e))
  · exact wo_map (wo_mapM _ fun _ => wo_down (vok_sec (fun _ e => by cases e) fun _ _ e => by cases e))
  · exact wo_down (vok_plain fun _ _ e => by cases e)
theorem wo_message (b : Message G) : WO H (l.message b) := by
  refine wo_map (wo_mapM _ fun f => ?_)
  refine wo_then (wo_entry b f) fun x => ?_
  cases f <;> first | exact wo_pure |
    exact wo_map (wo_mapM _ fun _ => wo_down (vok_sec (fun _ e => by cases e) fun _ _ e => by cases e))
theorem wo_put (c : ℕ) (y : Response G) : WO H (l.put c y) := by
  cases y <;> first | exact wo_modify (wo_message _) | exact wo_modify wo_pure
theorem wo_spoiled (x : Cut G) : WO H (l.spoiled x) := by
  refine wo_map (wo_filterM _ ?_)
  rintro ⟨⟨f, j⟩, y⟩
  cases f <;> first | exact wo_pure | exact wo_map (wo_down (vok_sec (fun _ e => by cases e) fun _ _ e => by cases e))
theorem wo_keyed (x : Cut G) (s : Wires G) : WO H (l.keyed k x s) := by
  unfold Link.keyed
  refine wo_ite' wo_pure (wo_hash _ _) fun y => ?_
  refine wo_then (wo_mapM _ fun _ => ?_) fun got => wo_then (wo_mapM _ fun _ =>
    wo_map (wo_down (vok_sec (fun _ e => by cases e) fun _ _ e => by cases e))) fun _ => wo_pure
  exact wo_need (wo_map (wo_down (vok_sec (fun _ e => by cases e) fun _ _ e => by cases e)))
theorem wo_keyHash (key : KeyInfo) : WO H (keyHash (G := G) key) :=
  wo_then (wo_down (vok_plain fun _ _ e => by cases e)) fun _ => wo_then (wo_hash _ _) fun _ => wo_hash _ _
theorem wo_reply (c : ℕ) (common private' : Bytes) : WO H (l.reply k c common private') := by
  unfold Link.reply
  refine wo_get fun s => wo_need (wo_modify ?_)
  rcases e : l.cut common private' with _ | x
  · exact wo_fail
  dsimp only
  suffices rest : WO H _ by
    rcases x.listed l.party with _ | y
    · exact rest
    · exact wo_then (wo_entry _ _) fun _ => wo_need rest
  refine wo_then (wo_spoiled x) fun bad => wo_ite' (wo_hash _ _) wo_pure fun rid => wo_then (wo_hash _ _) fun dg => ?_
  refine wo_ite' (wo_keyed x s) wo_pure fun l' => ?_
  refine wo_ite' (wo_down (vok_audit _ _)) wo_pure fun a => ?_
  refine wo_then (wo_down (vok_plain fun _ _ e => by cases e)) fun before => wo_then (wo_down (vok_plain fun _ _ e => by cases e))
    fun said => wo_then (wo_down (vok_plain fun _ _ e => by cases e)) fun now => ?_
  split_ifs
  all_goals first | exact wo_modify (wo_put _ _) | exact wo_put _ _
theorem wo_start (j : Party G) (t : MoulinMajority.Task G) (keys : Party G → ℕ) (parts : List Bytes) (version : Bytes) (s : Wires G) : WO H (do
      need' (version = text "moulin-m-1")
      let c ← MoulinMajority.down .count
      let .sent b ← MoulinMajority.down (.start j t) | failure
      let l : Link G := { party := j, task := t, parts := parts, runBelow := .inl c, first := c, keys := keys }
      MoulinMajority.down (.sec .source)
      let sent ← ((l.fields.filter (j ∈ ·.senders t)).flatMap (·.targets t j)).mapM fun i => do
        let key := ((s.committees.lookup (G.committee i)).elim [] (·.1) |>.drop (3 + 1568 * (G.point i - 1))).take 1568
        need' (k.K.key key)
        let some y ← MoulinMajority.down (.sec (.enc (if i ∈ G.corrupt then .inr key else .inl (k.host i)))) | failure
        pure (i, y)
      if t.attempts = 0 then MoulinMajority.down (.sec .source)
      let nonce ← MoulinMajority.down (.sec .nonce)
      let seeds ← (List.range (if j ∈ t.rounders then t.candidates else 0)).mapM fun _ => MoulinMajority.down (.sec .seed)
      let l := { l with nonce := nonce, seeds := seeds, sent := fun i => (sent.lookup i).getD ([], 0) }
      modify fun s => { s with links := s.links ++ [l] }
      l.put s.links.length (.sent b) : W G Bytes) := by
  have sec : ∀ {x : SecretCall G} (hx : x.kept = false), (∀ f, x ≠ .ask f) → (∀ y n, x ≠ .hedge y n) → WO H (MoulinMajority.down (.sec x hx)) :=
    fun hx a b => wo_down (vok_sec a b)
  refine wo_need (wo_then (wo_down (vok_plain fun _ _ e => by cases e)) fun c => wo_then (wo_down (vok_plain fun _ _ e => by cases e))
    fun y => ?_)
  cases y <;> try exact wo_fail
  refine wo_then (sec rfl (fun _ e => by cases e) fun _ _ e => by cases e) fun _ => wo_then (wo_mapM _ fun i =>
    wo_need (wo_then (sec rfl (fun _ e => by cases e) fun _ _ e => by cases e) fun y => ?_)) fun sent => ?_
  · cases y; exacts [wo_fail, wo_pure]
  · dsimp only
    split_ifs
    all_goals first
      | exact wo_then (sec rfl (fun _ e => by cases e) fun _ _ e => by cases e) fun _ =>
          wo_then (sec rfl (fun _ e => by cases e) fun _ _ e => by cases e) fun nonce =>
            wo_then (wo_mapM _ fun _ => sec rfl (fun _ e => by cases e) fun _ _ e => by cases e) fun seeds => wo_modify (wo_put _ _)
      | exact wo_then (sec rfl (fun _ e => by cases e) fun _ _ e => by cases e) fun nonce =>
          wo_then (wo_mapM _ fun _ => sec rfl (fun _ e => by cases e) fun _ _ e => by cases e) fun seeds => wo_modify (wo_put _ _)
theorem wo_opening (j : Party G) (data : Bytes) : WO H (MoulinMajority.startRun k j data) := by
  unfold MoulinMajority.startRun
  refine wo_get fun s => ?_
  split
  swap; · exact wo_fail
  dsimp only
  split
  swap; · exact wo_fail
  split
  · exact wo_need (wo_start j _ _ _ _ s)
  · exact wo_then (wo_keyHash _) fun _ => wo_need (wo_start j _ _ _ _ s)
  · exact wo_then (wo_keyHash _) fun _ => wo_need (wo_start j _ _ _ _ s)
  · split
    swap; · exact wo_fail
    exact wo_then (wo_keyHash _) fun _ => wo_need (wo_start j _ _ _ _ s)
  · exact wo_fail
theorem wo_act (x : ByteMove G) (hx : RealOk H x) : WO H (act k x) := by
  cases x with
  | committee ρ data => exact wo_get fun s => wo_then (wo_hash _ _) fun _ => wo_need (wo_set wo_pure)
  | outside h ct y i j low high =>
    refine wo_get fun s => wo_then (by cases y <;> exact wo_hash _ _) fun _ => wo_need (wo_set ?_)
    exact wo_down (vok_sec (fun _ e => by cases e) fun _ _ e => by cases e)
  | hedge y n =>
    refine wo_then (wo_down ?_) fun _ => wo_pure
    intro x' hx' e
    cases e
    exact ⟨fun _ e => (by cases e), fun y' n' e => (by cases e; exact hx.2 y n rfl)⟩
  | start j data => exact wo_opening j data
  | reply c common private' =>
    refine wo_get fun s => ?_
    rcases e : s.links[c]? with _ | l
    exacts [wo_fail, wo_reply c common private']
  | abort c =>
    refine wo_get fun s => ?_
    rcases e : s.links[c]? with _ | l
    · exact wo_fail
    refine wo_need (wo_modify (wo_then (wo_down (vok_plain fun _ _ e => by cases e)) fun y => ?_))
    cases y; exacts [wo_fail, wo_pure]
  | sign c data =>
    refine wo_get fun s => ?_
    rcases e : s.links[c]? with _ | l
    · exact wo_fail
    dsimp only
    split
    swap; · exact wo_fail
    refine wo_need (wo_then (wo_down (vok_plain fun _ _ e => by cases e)) fun _ => wo_then (wo_down (vok_plain fun _ _ e => by cases e))
      fun y => ?_)
    cases y <;> try exact wo_fail
    exact wo_then (wo_hash _ _) fun _ => wo_set (wo_put _ _)
  | refused c o =>
    refine wo_get fun s => ?_
    rcases e : s.links[c]? with _ | l
    · exact wo_fail
    exact wo_need (wo_map (wo_mapM _ fun _ => wo_down (vok_sec (fun _ e => by cases e) fun _ _ e => by cases e)))
  | _ => exact wo_fail
theorem wire_answer_ok (x : ByteMove G) (hx : RealOk H x) (s : Wires G) : AsksOnly (VOk H) (Wires.answer k x s) := by
  cases x with
  | ora z => exact ⟨vok_plain (fun _ _ e => by cases e), fun _ => trivial⟩
  | fn f =>
    have hf := hx.1 f rfl
    show AsksOnly _ ((·, s) <$> callFun f)
    refine asksOnly_bind _ _ ?_ fun _ => trivial
    cases f with
    | g w y =>
      refine ⟨fun x' hx' e => ?_, fun r => ?_⟩
      · cases e; exact ⟨fun f' e => (by cases e; exact hf), fun _ _ e => (by cases e)⟩
      · show AsksOnly _ (if h : _ then _ else _)
        split
        · exact ⟨vok_plain (fun _ _ e => by cases e), fun _ => trivial⟩
        · trivial
    | hash y => exact ⟨fun x' hx' e => (by cases e; exact ⟨fun f' e => (by cases e; exact hf), fun _ _ e => (by cases e)⟩), fun _ => trivial⟩
    | prf a w y => exact ⟨fun x' hx' e => (by cases e; exact ⟨fun f' e => (by cases e; exact hf), fun _ _ e => (by cases e)⟩), fun _ => trivial⟩
  | _ => exact wo_act (k := k) _ hx s
end
end Refine.MoulinMajorityFull
