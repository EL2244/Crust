import MoulinHelped.Proof.CallWireRun
open MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ σ' : Mach G} {l : Link G} {b : Message G}

structure Base (k : Kit G) (g : Fix') : Prop where (shut : ShutStep) (vault : Vaulted) (ok : k.Ok) (law : Lawful g)
def Plain (t : Task G) : Field G → Prop | .ciphertexts .. => False | .echo _ _ to' .. => to' ⊆ t.partyList ∧ to'.Nodup | _ => True
theorem batch_new {t : Task G} (h : Batch t) : t.receivers = ∅ := by cases t <;> first | rfl | simpa using h.2
theorem plain_fields (h : Batch l.task) : ∀ f ∈ l.fields, Plain l.task f := by
  have w : dealtTo l.task true ⊆ l.task.partyList := fun _ u => mem_olds.2 (l.task.holders_subset ((mem_sort _).1 u))
  have o : l.task.partyList.Nodup := sort_nodup ..
  have w₁ : (dealtTo l.task true).Nodup := sort_nodup ..
  unfold Link.fields; split_ifs
  · refine Keep.mem_getD (P := fun F => ∀ f ∈ F, Plain l.task f) ?_ nofun
    rcases e : l.task with _ | ⟨S, key, K, _ | k, w'⟩ | _ <;> rw [e] at h w o w₁ <;> try simpa using h.2
    · simp [Task.rounds, checkRounds, Plain, o]
    · simp [Task.rounds, Plain, w, w₁]
  · exact Keep.mem_getD (P := fun F => ∀ f ∈ F, Plain l.task f) (by simp [fastRounds, Plain]) nofun
  · exact Keep.mem_getD (P := fun F => ∀ f ∈ F, Plain l.task f) (by simp [onlineRounds, Plain, o]) nofun
theorem first_fields (h : Batch l.task) (n : l.n = 0) (c : l.attempts = 0) : l.fields = [.nonces, .octets (l.task.rounders.sort (· ≤ ·))] := by
  rw [Link.fields, if_pos c, n]
  rcases e : l.task with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> rw [e] at h <;> first | rfl | simpa using h.2
theorem target_other (h : Batch l.task) {f j} (m : f ∈ l.fields) (u : Field.Tags f) (mj : j ∈ f.targets l.task l.party) : j ∈ others l := by
  have := plain_fields h f m
  have e : j ∈ l.task.partyList.erase l.party := by
    cases f <;> try cases u
    · have := this.2.mem_erase_iff.1 mj |>.imp_right (this.1 ·); exact (List.mem_erase_of_ne this.1).2 this.2
    · exact mj
  rw [others, show l.task.receiverList = [] by simp [Task.receiverList, batch_new h], List.append_nil]; exact e
structure Able (s : HiddenStore G) (l : Link G) : Prop where
  batch : Batch l.task
  armed : Armed s l
  nonce : l.nonce.length = 64
  seeds : l.n ≤ 3 → l.seeds.length = if l.party ∈ l.task.rounders then l.task.candidates else 0
  audited : l.n = 3 → l.attempts = 0 → #l.audited = l.task.audits ∧ l.audited ⊆ range l.task.candidates
  zero : l.n = 0 → l.attempts = 0
theorem Able.later {a a' : HiddenStore G} (h : Later g a a') (u : Able a l) : Able a' l := ⟨u.1, u.2.later h, u.3, u.4, u.5, u.6⟩
variable (B : Base k g)
include B
theorem step_on {x y} (c : Clean (sh σ)) (h : Step k g x σ y σ') (z : σ'.1.1 = σ.1.1) : On g σ σ' :=
  let u := B.shut G k g B.ok B.law x σ y σ' h c; ⟨z, u.1, u.2⟩
theorem sure_sec {x free} (c : Clean (sh σ)) : Sure k g (down (.sec x free)) s σ fun y σ' =>
    On g σ σ' ∧ Gave g σ σ' (.sec x free) y ∧ Acts k g (sh (view σ)) x y (sh (view σ')) := sure_down fun y σ' h =>
  ⟨step_on B c h (h.does B.ok).1.1, B.vault G k g B.ok B.law _ σ y σ' h c, (h.does B.ok).1.2.1⟩
theorem sure_hash {w p} (c : Clean (sh σ)) : Sure k g (Hash w p) s σ fun y σ' => On g σ σ' ∧ y = hashOf g w p :=
  (sure_sec B c).mono fun _ _ u => ⟨u.1, u.2.2.2⟩
theorem sure_look (c : Clean (sh σ)) : Sure k g (down .look) s σ fun y σ' => On g σ σ' ∧
    y = ((lt σ).runs.map (·.log.head?.elim .other (·.1.step)), (lt σ).stored.map fun y => (y.1, y.2.1)) := sure_down fun _ _ h =>
  ⟨step_on B c h (congrArg (·.1) (h.does B.ok).1.1), (h.does B.ok).1.2⟩
theorem sure_tags {f} (c : Clean (sh σ)) (a : Able (sh σ) l) (m : f ∈ l.fields) (tg : Field.Tags f) (name : String) (y : Party G → Bytes) :
    Sure k g ((f.targets l.task l.party).mapM fun j => down (.sec (.tag (l.keys j) (l.tagged name l.party j (y j))))) s σ
      fun out σ' => On g σ σ' ∧ List.Forall₂ (Tagged g (sh σ') l name y) (f.targets l.task l.party) out := by
  have n : 1 ≤ l.n := Nat.pos_of_ne_zero fun n => by simpa [tg] using (no_tag_first n (a.zero n)).2 f m
  refine sure_mapM (fun s => Tagged g s l name y) (fun _ _ _ _ h u => u.later h) _ c fun j mj σ₁ o =>
    (sure_sec B o.clean).mono fun τ σ₂ u => ⟨u.1, u.2.1.1, fun hj => ?_⟩
  obtain ⟨e, he⟩ := ((a.armed.later o.later).2 n).2 j (target_other a.batch m tg mj) hj
  exact ⟨e, get_of_prefix u.1.later.pairs he, u.2.1.2 e he⟩
theorem sure_octets {R} (c : Clean (sh σ)) (a : Able (sh σ) l) (m : Field.octets R ∈ l.fields) (u : l.party ∈ R) :
    Sure k g (l.entry b (.octets R)) s σ fun d σ' => On g σ σ' ∧ ∃ x, Piece g (sh σ') l b (.octets R) x ∧ d = x.flatten := by
  simp only [Link.entry, Piece]
  split
  · rename_i n
    have r : l.party ∈ l.task.rounders := by
      rw [first_fields a.batch n (a.zero n)] at m
      obtain rfl : R = _ := by simpa using m
      simpa using u
    refine sure_map ((sure_mapM (fun s (y : ℕ × ℕ) => Briefed g s y.1 "seed" [l.nonce, le 2 (l.task.number l.party), le 2 y.2])
      (fun _ _ _ _ h u => u.later h) _ c fun y my σ₁ o => (sure_sec B o.clean).mono fun _ _ v => ⟨v.1, v.2.1 ?_⟩).mono
      fun x _ v => ⟨v.1, x, by rw [if_pos n]; exact ⟨by rw [a.seeds (by omega), if_pos r], v.2⟩, rfl⟩)
    exact (a.armed.later o.later).1 _ (List.fst_mem_of_mem_zipIdx my)
  · rename_i n
    refine sure_map ((sure_mapM (fun s j => Briefed g s (l.runs j) "key" (l.sid :: (l.ends j).map (le 2 ∘ l.task.number)))
      (fun _ _ _ _ h u => u.later h) _ c fun j mj σ₁ o => (sure_sec B o.clean).mono fun _ _ v => ⟨v.1, v.2.1 ?_⟩).mono
      fun x _ v => ⟨v.1, x, by rw [if_neg (by omega), if_pos n]; exact v.2, rfl⟩)
    exact ((a.armed.later o.later).2 n.ge).1 j mj
  · rename_i n0 n1
    have n0 : l.n ≠ 0 := n0
    have n1 : l.n ≠ 1 := n1
    obtain ⟨t0, n3, r, -⟩ := octets_at m (by omega) u
    obtain ⟨a1, a2⟩ := a.audited n3 t0
    refine sure_down fun d σ₁ h => ⟨step_on B c h (congrArg (·.1) (h.does B.ok).1), ?_⟩
    obtain ⟨x, v, e⟩ := B.vault G k g B.ok B.law _ σ d σ₁ h c fun i mi => a.armed.1 _ (by
      have : i < l.seeds.length := by rw [a.seeds n3.le, if_pos r]; exact mem_range.1 (a2 mi)
      rw [List.getD_eq_getElem _ _ this]; exact List.getElem_mem _)
    exact ⟨x, by rw [if_neg n0, if_neg n1]; exact ⟨a1, v⟩, e⟩
omit B in
theorem wrote_of {a : HiddenStore G} (L : List (Field G)) {out : List Bytes} (h : List.Forall₂ (fun f d => ∃ x, Piece g a l b f x ∧ d = x.flatten)
    (L.filter (l.party ∈ ·.senders l.task)) out) : ∃ p : Parts G, p.map (·.1) = L ∧
      (∀ x ∈ p, if l.party ∈ x.1.senders l.task then Piece g a l b x.1 x.2 else x.2 = []) ∧ out.flatten = flat p := by
  induction L generalizing out with
  | nil => cases h; exact ⟨[], rfl, nofun, rfl⟩
  | cons f L ih =>
    by_cases u : l.party ∈ f.senders l.task
    · rw [List.filter_cons_of_pos (by simpa using u)] at h
      obtain _ | ⟨⟨x, v, rfl⟩, h⟩ := h
      obtain ⟨p, e, w, o⟩ := ih h
      exact ⟨(f, x) :: p, by simp [e], List.forall_mem_cons.2 ⟨by rwa [if_pos u], w⟩, by simp [flat, o]⟩
    · rw [List.filter_cons_of_neg (by simpa using u)] at h
      obtain ⟨p, e, w, o⟩ := ih h
      exact ⟨(f, []) :: p, by simp [e], List.forall_mem_cons.2 ⟨by rw [if_neg u], w⟩, by simp [flat, o]⟩
theorem sure_message (c : Clean (sh σ)) (a : Able (sh σ) l) :
    Sure k g (l.message b) s σ fun d σ' => On g σ σ' ∧ ∃ p, Wrote g (sh σ') l b p ∧ d = flat p := by
  refine sure_map ((sure_mapM (fun a f d => ∃ x, Piece g a l b f x ∧ d = x.flatten)
    (fun _ _ _ _ h u => u.imp fun _ v => ⟨v.1.later h, v.2⟩) _ c fun f mf σ₁ o => ?_).mono fun out _ v => ⟨v.1, ?_⟩)
  swap
  · obtain ⟨p, e, w, o⟩ := wrote_of _ v.2; exact ⟨p, ⟨e, w⟩, o⟩
  obtain ⟨m, u⟩ := List.mem_filter.1 mf; replace u := of_decide_eq_true u
  have a := a.later o.later
  cases f with
  | echo name by' to' f more =>
    exact sure_map ((sure_tags B o.clean a m rfl name fun _ => _).mono fun τ _ v => ⟨v.1, _, ⟨τ, rfl, v.2⟩, rfl⟩)
  | batched name w => exact sure_map ((sure_tags B o.clean a m rfl name _).mono fun τ _ v => ⟨v.1, _, ⟨τ, rfl, v.2⟩, rfl⟩)
  | octets R => exact sure_then (sure_octets B o.clean a m u) fun _ _ v => sure_pure v
  | ciphertexts => exact (plain_fields a.batch _ m).elim
  | word => cases u
  | image => cases u
  | clear => cases u
  | packed => exact sure_pure ⟨.refl o.clean, _, rfl, List.flatMap_def ..⟩
  | nonces => exact sure_pure ⟨.refl o.clean, _, ⟨rfl, a.nonce⟩, by simp⟩
  | deal => exact sure_pure ⟨.refl o.clean, _, rfl, List.flatMap_def ..⟩
  | sum _ f => exact sure_pure ⟨.refl o.clean, _, rfl, by rw [if_pos (batch_new a.batch)]; exact (List.flatten_singleton ..).symm⟩
  | _ => exact sure_pure ⟨.refl o.clean, _, rfl, (List.flatten_singleton ..).symm⟩
theorem tr_put {c x} (cl : Clean (sh σ)) (a : Able (sh σ) l) (lt : c < s.links.length) : Tr k g (l.put c x) s σ fun y s' σ' =>
    On g σ σ' ∧ Put g l c x y (s', σ') ∧ s'.stored = s.stored ∧ ∃ l', s'.links = s.links.set c l' := by
  cases x with
  | sent b => exact tr_modify (Tr.mono (sure_message B cl a) fun _ _ _ ⟨_, e, e', o, p, w, d⟩ => by
      subst e'; exact ⟨o, ⟨List.getElem?_set_self lt, p, w, d ▸ e⟩, rfl, _, rfl⟩)
  | complaint j => exact tr_modify (tr_pure ⟨.refl cl, ⟨List.getElem?_set_self lt, rfl⟩, rfl, _, rfl⟩)
  | _ => exact tr_modify (tr_pure ⟨.refl cl, ⟨List.getElem?_set_self lt, rfl⟩, rfl, _, rfl⟩)
end MoulinHelped.ByteBlame.Road
