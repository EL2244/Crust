import MoulinHelped.Witness.Bytes.RunKeysHT
import MoulinHelped.Witness.Bytes.RunKeysW
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.ByteMove.Wit
open MoulinHelped.ByteMove.Run (Tri kit)
open MoulinHelped.Approvals (Path)
variable {β γ ι : Type} {tab : (z : LZ kit) → LV kit z} {g : Oracles} {h : Bytes → Dig}
  {L : ByteMove.Run.Low ByteMove.Run.Below g h}

def LB (l : Link Tri) (m : ByteMove.Run.Below) : Prop := ∀ j, l.keys j < m.2.1.pairs.length ∨ l.keys j = 0
def Mono (P : WPre) : Prop := ∀ w m m', P w m → PrGrow kit m.2 m'.2 → P w m'

theorem lb_grow {l : Link Tri} {m m' : ByteMove.Run.Below} (hl : LB l m) (gr : PrGrow kit m.2 m'.2) : LB l m' := fun j =>
  (hl j).imp (fun a => lt_of_lt_of_le a (pk_len gr)) id
theorem mono_kinv : Mono KInv := fun _ _ _ h gr => kinv_grow h gr
theorem mono_and {P Q : WPre} (a : Mono P) (b : Mono Q) : Mono fun w m => P w m ∧ Q w m :=
  fun w m m' h gr => ⟨a w m m' h.1 gr, b w m m' h.2 gr⟩
theorem mono_lb (l : Link Tri) : Mono fun _ m => LB l m := fun _ _ _ h gr => lb_grow h gr

theorem kinv_set_link {w : Wires Tri} {m : ByteMove.Run.Below} (hk : KInv w m) (c : ℕ) {l : Link Tri} (hl : LB l m) :
    KInv { w with links := w.links.set c l } m := by
  refine ⟨hk.1, fun l' ml j => ?_, hk.2.2⟩
  rcases List.mem_or_eq_of_mem_set ml with ml | e
  · exact hk.2.1 l' ml j
  · rw [e]; exact hl j
theorem kinv_add_link {w : Wires Tri} {m : ByteMove.Run.Below} (hk : KInv w m) {l : Link Tri} (hl : LB l m) :
    KInv { w with links := w.links ++ [l] } m := by
  refine ⟨hk.1, fun l' ml j => ?_, hk.2.2⟩
  rcases List.mem_append.1 ml with ml | ml
  · exact hk.2.1 l' ml j
  · rw [List.mem_singleton.1 ml]; exact hl j
theorem kinv_add_recs {w : Wires Tri} {m : ByteMove.Run.Below} (hk : KInv w m) {l : Link Tri} (hl : LB l m)
    (ys : List (Party Tri × KeyInfo)) (dg : Bytes) :
    KInv { w with stored := ys.map (fun y => (l.party, dg, y.2, l.keys)) ++ w.stored } m := by
  refine ⟨hk.1, hk.2.1, fun x mx j => ?_⟩
  rcases List.mem_append.1 mx with mx | mx
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 mx; exact hl j
  · exact hk.2.2 x mx j

theorem ht_ite {Pre : WPre} {c : Prop} [Decidable c] {p q : W Tri β} {Post : β → WPre} (u : HT L Pre p Post) (v : HT L Pre q Post) :
    HT L Pre (if c then p else q) Post := by
  split
  exacts [u, v]
theorem ht_keep_need {P : WPre} {p : Prop} : HT L P (need' p) fun _ => P := ht_need fun _ _ _ h => h
theorem ht_keep_pure {P : WPre} {b : β} : HT L P (pure b) fun _ => P := ht_pure fun _ _ h => h
theorem ht_filterAux {P : WPre} (f : ι → W Tri Bool) (u : ∀ a, HT L P (f a) fun _ => P) :
    ∀ (xs acc : List ι), HT L P (List.filterAuxM f xs acc) fun _ => P
  | [], acc => by unfold List.filterAuxM; exact ht_pure fun _ _ h => h
  | a :: xs, acc => by
    unfold List.filterAuxM
    exact ht_bind (u a) fun b => ht_filterAux f u xs _
theorem ht_filterM {P : WPre} (f : ι → W Tri Bool) (u : ∀ a, HT L P (f a) fun _ => P) (xs : List ι) :
    HT L P (xs.filterM f) fun _ => P := by
  unfold List.filterM
  exact ht_bind (ht_filterAux f u xs []) fun _ => ht_pure fun _ _ h => h

variable (ht : PrZero kit tab)
  (hL : ∀ q m r m', L.act q m r m' → (r, m') ∈ (fixed tab (Hop.raise (handler kit q m))).support)
include ht hL

theorem ht_keep_down {P : WPre} (hP : Mono P) (x : Vault Tri) : HT L P (down x) fun _ => P :=
  ht_down fun w m _ m' h a => hP w m m' h (pr_step kit ht (hL _ _ _ _ a))
theorem ht_keep_hash {P : WPre} (hP : Mono P) (s : String) (parts : List Bytes) : HT L P (Hash s parts) fun _ => P :=
  ht_keep_down ht hL hP _
theorem ht_entry {P : WPre} (hP : Mono P) (l : Link Tri) (b : Message Tri) (f : Field Tri) :
    HT L P (l.entry b f) fun _ => P := by
  unfold Link.entry
  split
  · exact ht_pure fun _ _ h => h
  · exact ht_pure fun _ _ h => h
  · exact ht_pure fun _ _ h => h
  · exact ht_pure fun _ _ h => h
  · exact ht_pure fun _ _ h => h
  · exact ht_pure fun _ _ h => h
  · exact ht_pure fun _ _ h => h
  · split
    · refine ht_map (ht_mapM (fun i => ?_) _)
      rcases i with ⟨x, c⟩
      exact ht_keep_down ht hL hP _
    · refine ht_map (ht_mapM (fun j => ?_) _)
      exact ht_keep_down ht hL hP _
    · exact ht_keep_down ht hL hP _
  · exact ht_pure fun _ _ h => h
theorem ht_spoiled {P : WPre} (hP : Mono P) (l : Link Tri) (x : Cut Tri) : HT L P (l.spoiled x) fun _ => P := by
  unfold Link.spoiled
  refine ht_map (ht_filterM _ (fun a => ?_) _)
  rcases a with ⟨⟨f, j⟩, y⟩
  dsimp only
  split
  · exact ht_map (ht_keep_down ht hL hP _)
  · exact ht_map (ht_keep_down ht hL hP _)
  · exact ht_pure fun _ _ h => h
theorem ht_message {P : WPre} (hP : Mono P) (l : Link Tri) (b : Message Tri) : HT L P (l.message b) fun _ => P := by
  unfold Link.message
  refine ht_map (ht_mapM (fun f => ?_) _)
  refine ht_bind (ht_entry ht hL hP l b f) fun x => ?_
  dsimp only
  split
  · refine ht_map (ht_mapM (fun j => ?_) _)
    exact ht_keep_down ht hL hP _
  · refine ht_map (ht_mapM (fun j => ?_) _)
    exact ht_keep_down ht hL hP _
  · exact ht_pure fun _ _ h => h
theorem ht_keyed_keep {P : WPre} (hP : Mono P) (l : Link Tri) (x : Cut Tri) (s : Wires Tri) :
    HT L P (l.keyed kit x s) fun _ => P := by
  unfold Link.keyed
  dsimp only
  split
  all_goals
    refine ht_bind (Mid := fun _ => P) ?_ fun y => ?_
    · first
        | exact ht_pure fun _ _ h => h
        | exact ht_keep_hash ht hL hP _ _
    refine ht_bind (ht_mapM (fun e => ?_) _) fun got => ?_
    · exact ht_bind (ht_need fun _ _ _ h => h) fun _ => ht_map (ht_keep_down ht hL hP _)
    refine ht_bind (ht_mapM (fun j => ?_) _) fun runs => ht_pure fun _ _ h => h
    exact ht_map (ht_keep_down ht hL hP _)
theorem ht_keyed {P : WPre} (hP : Mono P) (l : Link Tri) (x : Cut Tri) (s : Wires Tri) :
    HT L (fun w m => P w m ∧ LB l m) (l.keyed kit x s) fun l' w m => P w m ∧ LB l' m := by
  intro w m b w' m' hp hq
  have k1 := ht_keyed_keep ht hL (mono_and hP (mono_lb l)) l x s w m b w' m' hp hq
  have kv := pk_keyed ht hL l x s w m b w' m' hp
  exact ⟨k1.1, fun j => (kv j).elim (fun e => by rw [e]; exact k1.2 j) fun a => .inl a⟩
theorem ht_put (l : Link Tri) (c : ℕ) (said : Response Tri) :
    HT L (fun w m => KInv w m ∧ LB l m) (l.put c said) fun _ w m => KInv w m := by
  unfold Link.put
  split
  · refine ht_bind (ht_modify (Post := fun _ w m => KInv w m) fun w m h => kinv_set_link h.1 c h.2) fun _ => ?_
    exact ht_message ht hL mono_kinv l _
  · refine ht_bind (ht_modify (Post := fun _ w m => KInv w m) fun w m h => kinv_set_link h.1 c h.2) fun _ => ?_
    exact ht_pure fun _ _ h => h
theorem ht_put_keys (l l' : Link Tri) (e : l'.keys = l.keys) (c : ℕ) (said : Response Tri) :
    HT L (fun w m => KInv w m ∧ LB l m) (l'.put c said) fun _ w m => KInv w m := by
  intro w m b w' m' hp hq
  exact ht_put ht hL l' c said w m b w' m' hp ⟨hq.1, fun j => by rw [e]; exact hq.2 j⟩
theorem ht_facts {P : WPre} (hP : Mono P) (l : Link Tri) (x : Cut Tri) (s : Wires Tri) (common : Bytes) :
    HT L P (l.facts x s common) fun _ => P := by
  unfold Link.facts
  refine ht_ite (ht_ite (ht_map (ht_keep_down ht hL hP _)) ht_keep_pure) ht_keep_pure
omit ht hL in
theorem ht_pure_bind {γ : Type} {Pre : WPre} {a : γ} {f : γ → W Tri Bytes} {Post} (u : HT L Pre (f a) Post) : HT L Pre (pure a >>= f) Post := u
theorem ht_owing {P : WPre} (hP : Mono P) (l l₀ : Link Tri) (e : l.keys = l₀.keys) (r : Broadcast Tri) :
    HT L (fun w m => P w m ∧ LB l₀ m) (l.owing r) fun l' w m => P w m ∧ LB l' m := by
  have M := mono_and hP (mono_lb l₀)
  have back {l' : Link Tri} (e' : l'.keys = l.keys) {w m} (u : P w m ∧ LB l₀ m) : P w m ∧ LB l' m :=
    ⟨u.1, fun j => by rw [e', e]; exact u.2 j⟩
  unfold Link.owing
  refine ht_ite (ht_bind (ht_keep_hash ht hL M _ _) fun _ => ?_) (ht_ite (ht_ite (ht_pure fun _ _ u => back rfl u) ?_) (ht_pure fun _ _ u => back rfl u))
  all_goals exact ht_bind (ht_keep_down ht hL M _) fun _ => ht_pure fun _ _ u => back rfl u
set_option maxHeartbeats 1000000 in
theorem ht_reply (l : Link Tri) (c : ℕ) (common private' : Bytes) :
    HT L (fun w m => KInv w m ∧ LB l m) (l.reply kit c common private') (fun _ w m => KInv w m) := by
  unfold Link.reply
  dsimp only
  refine ht_bind (Mid := fun s w m => KInv w m ∧ LB l m) (ht_get fun w m h => h) fun s => ?_
  refine ht_bind ht_keep_need fun _ => ?_
  refine ht_bind (ht_modify (Post := fun _ w m => KInv w m ∧ LB l m) fun w m h => ⟨kinv_set_link h.1 c h.2, h.2⟩) fun _ => ?_
  split
  · rename_i x _
    split
    · refine ht_bind (ht_entry ht hL (mono_and mono_kinv (mono_lb l)) l _ _) fun e => ?_
      refine ht_bind ht_keep_need fun _ => ?_
      refine ht_bind (ht_spoiled ht hL (mono_and mono_kinv (mono_lb l)) l x) fun bad => ?_
      repeat' first
        | (refine ht_ite ?_ ?_)
        | (refine ht_bind (ht_keyed ht hL mono_kinv _ x s) fun _ => ?_)
        | (refine ht_bind (ht_keep_down ht hL (mono_and mono_kinv (mono_lb _)) _) fun _ => ?_)
        | (refine ht_pure_bind ?_; beta_reduce)
        | (refine ht_bind (ht_facts ht hL (mono_and mono_kinv (mono_lb _)) _ _ _ _) fun _ => ?_)
        | (with_reducible refine ht_bind (p := Link.owing _ _) (Mid := fun l' w m => KInv w m ∧ LB l' m) ?_ fun _ => ?_
           exact ht_owing ht hL mono_kinv _ _ (by rfl) _)
        | (refine ht_bind (ht_modify (Post := fun _ w m => KInv w m ∧ LB _ m) fun w m hh => ⟨kinv_add_recs hh.1 hh.2 _ _, hh.2⟩) fun _ => ?_)
      all_goals exact ht_put_keys ht hL _ _ (by split <;> rfl) c _
    · refine ht_bind (ht_spoiled ht hL (mono_and mono_kinv (mono_lb l)) l x) fun bad => ?_
      repeat' first
        | (refine ht_ite ?_ ?_)
        | (refine ht_bind (ht_keyed ht hL mono_kinv _ x s) fun _ => ?_)
        | (refine ht_bind (ht_keep_down ht hL (mono_and mono_kinv (mono_lb _)) _) fun _ => ?_)
        | (refine ht_pure_bind ?_; beta_reduce)
        | (refine ht_bind (ht_facts ht hL (mono_and mono_kinv (mono_lb _)) _ _ _ _) fun _ => ?_)
        | (with_reducible refine ht_bind (p := Link.owing _ _) (Mid := fun l' w m => KInv w m ∧ LB l' m) ?_ fun _ => ?_
           exact ht_owing ht hL mono_kinv _ _ (by rfl) _)
        | (refine ht_bind (ht_modify (Post := fun _ w m => KInv w m ∧ LB _ m) fun w m hh => ⟨kinv_add_recs hh.1 hh.2 _ _, hh.2⟩) fun _ => ?_)
      all_goals exact ht_put_keys ht hL _ _ (by split <;> rfl) c _
  · exact ht_failure
end MoulinHelped.OnBytes.Witness
