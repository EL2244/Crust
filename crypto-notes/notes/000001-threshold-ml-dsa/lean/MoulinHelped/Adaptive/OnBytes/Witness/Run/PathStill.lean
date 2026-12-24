import MoulinHelped.Adaptive.OnBytes.Witness.Run.Defs
import MoulinHelped.Witness.OnBytes.RunBytesDraw
/-! # The wire draws nothing, so a path over the machine below it is a path of the game -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Witness.Run
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.ByteMove.Run.OnBytes (Still Still.bind)
variable {G : Setup} {β γ δ σ : Type}

def WS (p : W G β) : Prop := ∀ s, Still (p s)
theorem ws_bind {p : W G β} {f : β → W G γ} (u : WS p) (v : ∀ x, WS (f x)) : WS (p >>= f) := fun s => by
  have e : (p >>= f) s = p s >>= fun r => match r.1 with | some x => f x r.2 | none => .ret (none, r.2) := by
    show (p s >>= _) = _
    congr 1; funext r; rcases r with ⟨_ | x, s'⟩ <;> rfl
  rw [e]
  exact (u s).bind fun ⟨r, s'⟩ => by cases r; exacts [trivial, v _ s']
theorem ws_pure (x : β) : WS (pure x : W G β) := fun _ => trivial
theorem ws_failure : WS (failure : W G β) := fun _ => trivial
theorem ws_get : WS (get : W G (Wires G)) := fun _ => trivial
theorem ws_set (s : Wires G) : WS (set s : W G PUnit) := fun _ => trivial
theorem ws_modify (f : Wires G → Wires G) : WS (modify f : W G PUnit) := fun _ => trivial
theorem ws_down (y : Vault G) : WS (down y) := fun _ _ => trivial
theorem ws_hash (s p) : WS (Hash s p : W G Bytes) := ws_down _
theorem ws_map {p : W G β} (f : β → γ) (u : WS p) : WS (f <$> p) := ws_bind u fun x => ws_pure (f x)
theorem ws_need (P : Prop) : WS (need' P : W G Unit) := by unfold need'; split_ifs; exacts [ws_pure _, ws_failure]
theorem ws_ite {P : Prop} [Decidable P] {p q : W G β} (u : WS p) (v : WS q) : WS (if P then p else q) := by split_ifs <;> assumption
theorem ws_mapM (f : δ → W G β) (u : ∀ x, WS (f x)) : ∀ l : List δ, WS (l.mapM f)
  | [] => fun _ => trivial
  | x :: l => by rw [List.mapM_cons]; exact ws_bind (u x) fun b => ws_bind (ws_mapM f u l) fun _ => ws_pure _
theorem ws_filterM (f : δ → W G Bool) (u : ∀ x, WS (f x)) (l : List δ) : WS (l.filterM f) := by
  unfold List.filterM
  refine ws_bind ?_ fun _ => ws_pure _
  suffices h : ∀ (l acc : List δ), WS (List.filterAuxM f l acc) from h l []
  intro l
  induction l with
  | nil => intro acc; exact ws_pure _
  | cons x l ih => intro acc; exact ws_bind (u x) fun b => ih _
theorem ws_entry (l : Link G) (b : Message G) (f : Field G) : WS (l.entry b f) := by
  unfold Link.entry
  split
  all_goals repeat' (first | exact ws_pure _ | exact ws_down _ | refine ws_map _ ?_ | refine ws_mapM _ (fun _ => ?_) _ | split)
theorem ws_message (l : Link G) (b : Message G) : WS (l.message b) := by
  unfold Link.message
  refine ws_map _ (ws_mapM _ (fun f => ws_bind (ws_entry l b f) fun x => ?_) _)
  split
  all_goals repeat' (first | exact ws_pure _ | exact ws_down _ | refine ws_map _ ?_ | refine ws_mapM _ (fun _ => ?_) _)
theorem ws_put (l : Link G) (n : ℕ) (y : Response G) : WS (l.put n y) := by
  unfold Link.put
  split
  exacts [ws_bind (ws_modify _) fun _ => ws_message _ _, ws_bind (ws_modify _) fun _ => ws_pure _]
theorem ws_spoiled (l : Link G) (x : Cut G) : WS (l.spoiled x) := by
  unfold Link.spoiled
  refine ws_map _ (ws_filterM _ (fun y => ?_) _)
  dsimp only
  split
  all_goals first | exact ws_pure _ | exact ws_map _ (ws_down _)
theorem ws_keyed (k : Kit G) (l : Link G) (x : Cut G) (s : Wires G) : WS (l.keyed k x s) := by
  unfold Link.keyed
  repeat' (first | exact ws_pure _ | exact ws_need _ | exact ws_down _ | exact ws_hash _ _ | refine ws_bind ?_ fun _ => ?_ | refine ws_map _ ?_ | refine ws_mapM _ (fun _ => ?_) _ | refine ws_ite ?_ ?_)
theorem ws_keyHash (key : KeyInfo) : WS (keyHash (G := G) key) := by
  unfold keyHash
  repeat' (first | exact ws_down _ | exact ws_hash _ _ | refine ws_bind ?_ fun _ => ?_)
theorem ws_join {P : Prop} [Decidable P] {p q : W G β} {f : β → W G γ} (u : WS p) (v : WS q) (w : ∀ x, WS (f x)) :
    WS (if P then p >>= f else q >>= f) := ws_ite (ws_bind u w) (ws_bind v w)
theorem ws_owing (l : Link G) (r : Broadcast G) : WS (l.owing r) := by
  unfold Link.owing; split_ifs
  exacts [ws_bind (ws_hash _ _) fun _ => ws_map _ (ws_down _), ws_pure _, ws_map _ (ws_down _), ws_pure _]
theorem ws_facts (l : Link G) (x : Cut G) (s : Wires G) (common : Bytes) : WS (l.facts x s common) := by
  unfold Link.facts; split_ifs
  exacts [ws_map _ (ws_down _), ws_pure _, ws_pure _]
theorem ws_reply (k : Kit G) (l : Link G) (c a b) : WS (l.reply k c a b) := by
  unfold Link.reply
  refine ws_bind ws_get fun s => ws_bind (ws_need _) fun _ => ws_bind (ws_modify _) fun _ => ?_
  rcases l.cut a b with _ | x
  · exact ws_failure
  dsimp only
  suffices rest : WS _ by
    rcases x.listed l.party with _ | y
    · exact rest
    · exact ws_bind (ws_entry _ _ _) fun _ => ws_bind (ws_need _) fun _ => rest
  refine ws_bind (ws_spoiled _ _) fun bad => ws_join (ws_hash _ _) (ws_pure _) fun rid => ws_bind (ws_facts _ _ _ _) fun m => ws_bind (ws_hash _ _) fun dg => ?_
  refine ws_join (ws_keyed _ _ _ _) (ws_pure _) fun l' => ws_join (ws_down _) (ws_pure _) fun a => ?_
  refine ws_ite (ws_bind (ws_down _) fun _ => ws_bind (ws_map _ (ws_down _)) fun wide => ?_) (ws_bind (ws_pure _) fun wide => ?_)
  all_goals
    refine ws_bind (ws_owing _ _) fun l₂ => ws_bind (ws_down _) fun before => ws_bind (ws_down _) fun said => ws_bind (ws_down _) fun now =>
      ws_bind (ws_modify _) fun _ => ?_
    exact ws_ite (ws_bind (ws_modify _) fun _ => ws_put _ _ _) (ws_put _ _ _)
theorem ws_start (k : Kit G) (j : Party G) (t : Task G) (keys : Party G → ℕ) (parts : List Bytes) (version : Bytes) (s : Wires G) : WS (do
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
  suffices rest : WS _ by
    split_ifs
    exacts [ws_bind (ws_down _) fun _ => rest, rest]
  exact ws_bind (ws_down _) fun nonce => ws_bind (ws_mapM _ (fun _ => ws_down _) _) fun seeds => ws_bind (ws_modify _) fun _ => ws_put _ _ _
theorem ws_opening (k : Kit G) (j d) : WS (startRun k j d) := by
  unfold startRun
  refine ws_bind ws_get fun s => ?_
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
def Plainly : ByteMove G → Prop | .committee .. | .start .. | .reply .. | .abort _ => True | _ => False
theorem still_answer (k : Kit G) (x : ByteMove G) (u : Plainly x) (s : Wires G) : Still (s.answer k x) := by
  cases x with
  | committee ρ d => exact ws_bind ws_get (fun s => ws_bind (ws_hash _ _) fun _ => ws_bind (ws_need _) fun _ => ws_bind (ws_set _) fun _ => ws_pure _) s
  | start j d => exact ws_opening k j d s
  | reply c a b =>
    refine (?_ : WS (act k (.reply c a b))) s
    refine ws_bind ws_get fun s => ?_
    rcases s.links[c]? with _ | l
    exacts [ws_failure, ws_reply k l c a b]
  | abort c =>
    refine (?_ : WS (act k (.abort c))) s
    refine ws_bind ws_get fun s => ?_
    rcases s.links[c]? with _ | l
    · exact ws_failure
    refine ws_bind (ws_need _) fun _ => ws_bind (ws_modify _) fun _ => ws_bind (ws_down _) fun y => ?_
    cases y; exacts [ws_failure, ws_pure _]
  | _ => exact u.elim

theorem walk_of {k : Kit G} {g : Tab k} {act} (low : σ → (Mid G).σ × (Lows k).σ)
    (u : ∀ q m r m', act q m r m' → (r, low m') ∈ (fixed g (Hop.raise (handler k q (low m)))).support)
    {p : Prog (Vault G) Vault.Reply β} (s : Still p) {m b m'} (t : MoulinHelped.Approvals.Path act p m b m') : Walk k g (low m) p b (low m') := by
  induction p generalizing m with
  | ret a => obtain ⟨rfl, rfl⟩ := t; exact walk_ret k g _ _
  | draw => exact s.elim
  | ask x f ih => obtain ⟨y, z, a, t⟩ := t; exact walk_ask k g (u _ _ _ _ a) (ih y (s y) t)
end MoulinHelped.Adaptive.OnBytes.Witness.Run
