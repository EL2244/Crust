import Gyre.Adaptive.Proof.Bump
import Gyre.Adaptive.Proof.Affine
import Gyre.Engine.Proof.KeyIs
/-! # The record of a run is well formed, facts on hopeful states, and the stored key is the drawn key -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω ω₁ ω₂ : Coins p} {F : Finset (Party p)} {s s₁ : State p}
  {g N : ℕ} {π : Record p}

/-- Linked coins agree at each process that deals in no batch of the record for a party that never falls. -/
theorem Linked.same {G : Γ.Good} {k : KeyDraw} {δ : Fin N → G.Draw} (L : Linked G H E F π ω₁ ω₂ k δ) (m : ℕ)
    (h : ∀ b ∈ π.batches, ∀ i, ¬ Deals F b i m) : ω₁.of m = ω₂.of m := by
  obtain ⟨W, rfl, hW⟩ := L.moved
  funext t
  rw [of_plus]
  unfold nth; split
  · rename_i hm
    rcases hW ⟨m, hm⟩ with e | ⟨b, hb, _, _, _, i, -, d, -⟩
    · simp [e]
    · exact absurd d (h b hb i)
  · simp
theorem Basic.used_view (hN : Engine.Natural) (G : Γ.Good) (hp : Bound F) (B : Basic Γ H E ω F s) (hL : ¬ Lucky Γ H E ω s) {sid V k}
    (h : (sid, V, k) ∈ s.first) : ∃ j x, s.member sid j = some x ∧ lockView Γ H E s sid <+: x.view ∧
      LockedAt Γ H E sid (lockView Γ H E s sid) := by
  obtain ⟨hl, -, j, v, hs⟩ := B.first.2 sid V k h
  obtain ⟨x, hx, hV, -⟩ := hs
  obtain ⟨L, hLV, a⟩ := exists_lockedAt hl
  rw [B.lockView_eq hN G hp hL hx (hLV.trans hV) a]
  exact ⟨j, x, hx, hLV.trans hV, a⟩

theorem hopefulFormed : HopefulFormed := by
  have hN := Engine.natural
  rintro p Γ G H E g N F π ω s₀ hp ⟨h₀, s, h₁, hL, rfl, hg, hN'⟩
  have B := Reached.basic hp (skel_of_natural hN G) (h₀.trans h₁)
  have uses : ∀ b ∈ (record Γ H E g s).uses, ∃ name w B, b.sid.1 = .sign name w B := by
    intro b hb
    obtain ⟨sid, hs, rfl⟩ := List.mem_map.1 hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hs)
    obtain ⟨name, w, B, h, -⟩ : Signs g s x.1 := by simpa using (List.mem_filter.1 hx).2
    exact ⟨name, w, B, h⟩
  have core : ∀ b ∈ (record Γ H E g s).batches, b = used Γ H E s b.sid ∧ LockedAt Γ H E b.sid b.view ∧ ∃ D h V j,
      b.view = .dealt D h :: V ∧ p.T ≤ #D ∧ ∀ i, if i ∈ D then (b.sid.2 i).isSome ∧ ∃ k ∈ h i,
        (i ∈ F ∧ ∃ v ∈ k.points, j ∈ passing b.sid.2 k v) ∨
        (∃ y ∈ s.member b.sid i, y.own = some k) ∧ k = header (rowsOf b.sid) (ω.of ((b.sid.2 i).getD 0)) k.gamma
        else h i = none := by
    intro b hb
    obtain ⟨sid, V, k, hf, rfl⟩ := mem_batches hg hb
    obtain ⟨j, x, hx, hV, a⟩ := B.used_view hN G hp hL hf
    obtain ⟨D, h, U, o, e₁, -⟩ := a.shape
    obtain ⟨D', h', U', e₂, -, hT, ht⟩ := B.tested sid j x hx (by rintro e; rw [e, e₁] at hV; simp at hV)
    rw [e₁, e₂] at hV
    obtain ⟨e, -⟩ := List.cons_prefix_cons.1 hV
    cases e
    exact ⟨rfl, a, D, h, _, j, e₁, hT, ht⟩
  have dealer : ∀ b ∈ (record Γ H E g s).batches, ∀ i m, Deals F b i m →
      ∃ y, s.procs[m]? = some y ∧ y.party = i ∧ y.task = b.sid.1 ∧ y.members = some b.sid.2 := by
    rintro b hb i m ⟨D, h, V, e, hi, hC, hm⟩
    obtain ⟨-, -, D', h', V', j, e', -, ht⟩ := core b hb
    rw [e] at e'
    cases e'
    have := ht i
    rw [if_pos hi] at this
    obtain ⟨-, k, -, hk⟩ := this
    obtain ⟨⟨y, hy, -⟩, -⟩ := hk.resolve_left fun h => hC h.1
    obtain ⟨n, hn, hy⟩ := member_spec hy
    rw [hm] at hn
    cases hn
    exact ⟨y, hy⟩
  refine ⟨rfl, uses, ?_, fun b hb => ?_, fun b hb b' hb' i i' m d d' => ?_, ?_⟩
  · rw [Record.batches, List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨b, hb, e⟩ := List.mem_map.1 h
      obtain ⟨_, _, _, e'⟩ := uses b hb
      rw [e] at e'; cases e'
    · simp only [record, List.map_map]
      rw [show ((·.sid) ∘ used Γ H E s) = id from rfl, List.map_id]
      exact nodup_eraseDups _
  · obtain ⟨-, a, D, h, V, j, e, hT, ht⟩ := core b hb
    refine ⟨D, h, V, e, hT, a.1, a.2, fun i hi hC => ?_, fun i hi hC => ?_⟩ <;> have := ht i <;> rw [if_pos hi] at this <;>
      obtain ⟨-, k, hk, hc⟩ := this
    · obtain ⟨⟨y, hy, -⟩, e⟩ := hc.resolve_left fun h => hC h.1
      obtain ⟨n, hn, hy, -⟩ := member_spec hy
      exact ⟨⟨k, hk, by rw [e]; rfl, by rw [e]; rfl⟩, n, hn, (B.honest n y hy).1⟩
    · rcases hc with ⟨-, v, hv, -⟩ | ⟨⟨y, hy, -⟩, -⟩
      · exact ⟨k, hk, .inl (by rw [show k.points = some v from hv]; rfl)⟩
      · obtain ⟨n, hn, hy, hi', -⟩ := member_spec hy
        refine ⟨k, hk, .inr ⟨n, hn, fun b' hb' i' d => ?_⟩⟩
        obtain ⟨y', hy', a₁, -⟩ := dealer b' hb' i' n d
        obtain ⟨-, -, -, -, -, hF, -⟩ := d
        cases hy.symm.trans hy'
        exact hF (a₁ ▸ hi' ▸ hC)
  · obtain ⟨y, hy, a₁, a₂, a₃⟩ := dealer b hb i m d
    obtain ⟨y', hy', b₁, b₂, b₃⟩ := dealer b' hb' i' m d'
    rw [hy] at hy'
    cases hy'
    have e : b.sid = b'.sid := Prod.ext (a₂.symm.trans b₂) (Option.some.inj (a₃.symm.trans b₃))
    exact ⟨by rw [(core b hb).1, (core b' hb').1, e], a₁.symm.trans b₁⟩
  · obtain ⟨c₁, c₂, c₃⟩ := calls_fold (s.first.reverse.filter fun x => Signs g s x.1) [] (by simp)
    refine ⟨c₁, c₂.trans_le ?_, fun c hc => ?_⟩
    · refine le_trans ?_ hN'
      rw [List.length_nil, zero_add, ← List.sum_reverse (s.first.map _), ← List.map_reverse]
      exact (List.filter_sublist.map _).sum_le_sum (by simp)
    · obtain ⟨x, hx, e⟩ := (c₃ c hc).resolve_left (by simp)
      exact ⟨used Γ H E s x.1, List.mem_map.2 ⟨x.1, List.mem_eraseDups.2 (List.mem_map.2 ⟨x, hx, rfl⟩), rfl⟩, e⟩
/-- `s₁` is a last state that makes `s` hopeful. -/
structure Final (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ) (F : Finset (Party p)) (π : Record p) (ω : Coins p)
    (s s₁ : State p) : Prop where
  later : Later Γ H E ω F s s₁
  ext : Extends s s₁
  luck : ¬ Lucky Γ H E ω s₁
  basic : Basic Γ H E ω F s₁
  record : record Γ H E g s₁ = π
  born : (s₁.born[g]?).isSome
  count : (s₁.first.map (·.2.2)).sum ≤ N
  formed : Formed Γ H E F π N

theorem Hopeful.final (G : Γ.Good) (hp : Bound F) (h : Hopeful Γ H E g N F π ω s) : ∃ s₁, Final Γ H E g N F π ω s s₁ := by
  have hf := hopefulFormed p Γ G H E g N F π ω s hp h
  obtain ⟨h₀, s₁, h₁, hL, hr, hg, hN⟩ := h
  exact ⟨s₁, h₁, h₁.extends, hL, Reached.basic hp (skel_of_natural natural G) (h₀.trans h₁),
    hr, hg, hN, hf⟩
theorem Hopeful.not_lucky (h : Hopeful Γ H E g N F π ω s) : ¬ Lucky Γ H E ω s :=
  let ⟨_, _, h₁, hL, _⟩ := h; fun hl => hL (h₁.extends.lucky hl)
theorem Hopeful.basic (G : Γ.Good) (hp : Bound F) (h : Hopeful Γ H E g N F π ω s) : Basic Γ H E ω F s :=
  Reached.basic hp (skel_of_natural natural G) h.1

namespace Final
variable (G : Γ.Good) (hp : Bound F) (Z : Final Γ H E g N F π ω s s₁)
include G hp Z
theorem batch {b : Used p} (hb : b ∈ π.batches) : b = used Γ H E s₁ b.sid ∧ (∃ V k, (b.sid, V, k) ∈ s₁.first) ∧
    (∃ j x, s₁.member b.sid j = some x ∧ b.view <+: x.view) ∧ LockedAt Γ H E b.sid b.view ∧ TrueView Γ H E ω b.sid b.view ∧
    p.T ≤ #{j ∈ F | (b.sid.2 j).isSome} + #(b.lockers \ F) ∧ ∀ j, (j, b.sid) ∉ s₁.disclosed := by
  rw [← Z.record] at hb
  obtain ⟨sid, V, k, hf, rfl⟩ := mem_batches Z.born hb
  obtain ⟨j, x, hx, hV, a⟩ := Z.basic.used_view natural G hp Z.luck hf
  obtain ⟨-, h₂, h₃⟩ := Z.basic.used natural G hp Z.luck hf
  refine ⟨rfl, ⟨V, k, hf⟩, ⟨j, x, hx, hV⟩, a, (Z.basic.locked natural G hp Z.luck coinSound hx (skeleton_mono hV a.1)).prefix hV ?_, h₃, h₂⟩
  obtain ⟨D, h, U, o, e, -⟩ := a.shape
  exact fun h₀ => List.cons_ne_nil _ _ (e.symm.trans h₀)
theorem locker {b : Used p} (hb : b ∈ π.batches) {j} (hj : j ∈ b.lockers) :
    ∃ x, s₁.member b.sid j = some x ∧ b.view <+: x.view := by
  rw [(Z.batch G hp hb).1] at hj ⊢
  exact (mem_filter.1 hj).2
/-- The honest dealers of a batch of the record are its members. -/
theorem dealer {b : Used p} (hb : b ∈ π.batches) {i m} (d : Deals F b i m) : ∃ y, s₁.member b.sid i = some y := by
  obtain ⟨D, h, V, e, hi, hC, -⟩ := d
  obtain ⟨-, -, ⟨j, x, hx, hV⟩, -⟩ := Z.batch G hp hb
  obtain ⟨D', h', U', e₂, -, -, ht⟩ := Z.basic.tested b.sid j x hx (by rintro e'; rw [e, e'] at hV; simp at hV)
  rw [e, e₂] at hV
  obtain ⟨e₃, -⟩ := List.cons_prefix_cons.1 hV
  cases e₃
  have := ht i
  rw [if_pos hi] at this
  obtain ⟨-, k, -, hk⟩ := this
  exact (hk.resolve_left fun h => hC h.1).1.imp fun _ h => h.1
theorem deals_sid {b : Used p} (hb : b ∈ π.batches) {i m} (d : Deals F b i m) {sid j x} (hx : s₁.member sid j = some x)
    (hm : sid.2 j = some m) : sid = b.sid ∧ j = i := by
  obtain ⟨y, hy⟩ := Z.dealer G hp hb d
  obtain ⟨-, -, -, -, -, -, hm'⟩ := d
  obtain ⟨n, a₁, a₂, a₃, a₄, a₅⟩ := member_spec hx
  obtain ⟨n', b₁, b₂, b₃, b₄, b₅⟩ := member_spec hy
  rw [hm] at a₁; rw [hm'] at b₁
  cases a₁; cases b₁
  rw [a₂] at b₂; cases b₂
  exact ⟨Prod.ext (a₄.symm.trans b₄) (Option.some.inj (a₅.symm.trans b₅)), a₃.symm.trans b₃⟩
omit G hp in
theorem key_sid : ∃ M, s₁.born[g]? = some M ∧ π.key.sid = (.keygen, M) := by
  obtain ⟨M, hM⟩ := Option.isSome_iff_exists.1 Z.born
  exact ⟨M, hM, by rw [← Z.record]; simp [Engine.record, used, hM]⟩
omit G hp in
/-- A first release of key generation number `g`, or of a batch that signs under it, has its batch in the record. -/
theorem first_in_record {sid V k} (h : (sid, V, k) ∈ s₁.first)
    (hs : (sid.1 = .keygen ∧ s₁.born[g]? = some sid.2) ∨ Signs g s₁ sid) : ∃ b ∈ π.batches, b.sid = sid := by
  rcases hs with ⟨h₁, h₂⟩ | hs
  · obtain ⟨M, hM, e⟩ := Z.key_sid
    rw [h₂] at hM; cases hM
    exact ⟨π.key, List.mem_cons_self, e.trans (Prod.ext h₁.symm rfl)⟩
  · rw [← Z.record]
    exact ⟨used Γ H E s₁ sid, List.mem_cons_of_mem _ (List.mem_map.2 ⟨sid, List.mem_eraseDups.2 (List.mem_map.2
      ⟨(sid, V, k), List.mem_filter.2 ⟨List.mem_reverse.2 h, by simpa using hs⟩, rfl⟩), rfl⟩), rfl⟩
end Final
namespace Final
variable (G : Γ.Good) (hp : Bound F) (Z : Final Γ H E g N F π ω₁ s s₁) {k : KeyDraw} {δ : Fin N → G.Draw} (L : Linked G H E F π ω₁ ω₂ k δ)
include hp Z L
theorem tapePoly_same {sid : Sid p} (hs : ∀ b ∈ π.batches, b.sid ≠ sid) {j x D h V} (hx : s₁.member sid j = some x)
    (hV : x.view = .dealt D h :: V) : tapePoly ω₁ sid.2 D h = tapePoly ω₂ sid.2 D h := by
  obtain ⟨D', h', V', e, -, -, ht⟩ := Z.basic.tested sid j x hx (by simp [hV])
  rw [hV] at e
  cases e
  funext y
  refine sum_congr rfl fun i hi => ?_
  have := ht i
  rw [if_pos hi] at this
  obtain ⟨-, k, hk, hc⟩ := this
  have hk : h i = some k := hk
  have : rowPoly ω₁ sid.2 h i = rowPoly ω₂ sid.2 h i := by
    funext t
    rcases hc with ⟨-, v, hv, -⟩ | hc
    · have hv : k.points = some v := hv
      simp only [rowPoly, hk, hv]
    · obtain ⟨⟨z, hz, -⟩, e⟩ := hc
      obtain ⟨m, hm, -⟩ := member_spec hz
      have hv : k.points = none := by rw [e]; rfl
      have := L.same m fun b hb i' d => hs b hb (Z.deals_sid G hp hb d hz hm).1.symm
      simp only [rowPoly, hk, hv, hm, Option.getD_some, this]
  rw [this]
theorem keyPoly_same {j name v} (hd : (j, name, v) ∈ s₁.disk) (hn : name.members ≠ π.key.sid.2) :
    keyPoly Γ H E ω₁ name = keyPoly Γ H E ω₂ name := by
  obtain ⟨-, x, hx, hv, hs⟩ := Z.basic.stored j name v hd
  obtain ⟨D, h, V, e, -⟩ := Z.basic.tested _ j x hx (by intro h; rw [← hv, h] at hs; cases hs)
  have := Z.tapePoly_same G hp L (sid := (.keygen, name.members)) (fun b hb e => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hn (by rw [e])
    · obtain ⟨_, _, _, e'⟩ := Z.formed.uses b hb
      rw [e] at e'; cases e') hx e
  rw [hv] at e
  simp only [keyPoly, e]
  rw [show tapePoly ω₁ name.members D h = tapePoly ω₂ name.members D h from this]
theorem sharing_same {sid : Sid p} (hs : ∀ b ∈ π.batches, b.sid ≠ sid)
    (hn : ∀ name w B, sid.1 = .sign name w B → name.members ≠ π.key.sid.2) {j x} (hx : s₁.member sid j = some x)
    {V : View p} (h₀ : V ≠ []) (hV : V.head? = x.view.head?) : sharing Γ H E ω₁ sid V = sharing Γ H E ω₂ sid V := by
  obtain ⟨D, h, W, e, -⟩ := Z.basic.tested sid j x hx (by intro h; rw [h] at hV; cases V <;> simp_all)
  obtain ⟨U, rfl⟩ := head_eq e h₀ hV
  have hk : sid.1.keyPoly Γ H E ω₁ = sid.1.keyPoly Γ H E ω₂ := by
    obtain ⟨n, -, hn', -, ht, -⟩ := member_spec hx
    cases hs : sid.1 with
    | keygen => rfl
    | sign name w B =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (Z.basic.holds x (List.mem_of_getElem? hn') name w B (ht.trans hs))
      exact Z.keyPoly_same G hp L (stored_mem hv) (hn name w B hs)
  simp only [sharing]
  rw [hk, Z.tapePoly_same G hp L hs hx e]
theorem front_same_unlocked {sid : Sid p} (hs : ∀ b ∈ π.batches, b.sid ≠ sid) {j x} (hx : s₁.member sid j = some x)
    {V : View p} (h₀ : V ≠ []) (hV : V.head? = x.view.head?) (hl : (skeleton Γ H E sid V).2 = false) :
    (sharing Γ H E ω₁ sid V).1.front = (sharing Γ H E ω₂ sid V).1.front := by
  obtain ⟨D, h, W, e, -⟩ := Z.basic.tested sid j x hx (by intro h; rw [h] at hV; cases V <;> simp_all)
  obtain ⟨U, rfl⟩ := head_eq e h₀ hV
  rw [skeleton_bare natural G ω₂] at hl
  simp only [sharing] at hl ⊢
  rw [Z.tapePoly_same G hp L hs hx e]
  obtain ⟨task, M⟩ := sid
  cases task with
  | keygen => rfl
  | sign name w B =>
    simp only [programIn] at hl ⊢
    split
    · rename_i hc
      rw [if_pos hc] at hl
      rw [sign_eq] at hl
      rw [sign_eq, sign_eq]
      exact ((hole_batch _ _).before _ _ U hl).2.1.symm
    · rfl
end Final
theorem keyIs : KeyIs := by
  intro p Γ G H E g N F π ω₁ ω₂ k δ s i name hp L hh hs hg
  obtain ⟨s₁, Z⟩ := hh.final G hp
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
  have hd := stored_mem (Z.ext.stored hv)
  obtain ⟨M, hM, eS⟩ := Z.key_sid
  rw [Z.ext.born_get hg] at hM
  cases hM
  obtain ⟨-, x, hx, hxv, -⟩ := Z.basic.stored i name v hd
  obtain ⟨-, hst, -⟩ := Z.basic.keyPoly_spec natural G hp Z.luck hd ω₁
  obtain ⟨eU, -, -, a, tr, -⟩ := Z.batch G hp (b := π.key) List.mem_cons_self
  -- the member that stored is locked, at the record's transcript
  obtain ⟨D, h, V, e⟩ := ne_nil_of_kind (Γ := Γ) (H := H) (E := E) (sid := (.keygen, name.members)) (V := name.view)
    (by rw [kind_eq natural G ω₁, hst]; simp [Plan.front])
  have kind : ((bare Γ H E (.keygen, name.members) D).run V).1.front.1 = 7 := by
    rw [← skeleton_dealt _ D h, ← e, kind_eq natural G ω₁, hst]; rfl
  have lk : (skeleton Γ H E (.keygen, name.members) x.view).2 = true := by
    rw [hxv, e, skeleton_dealt]
    obtain ⟨b, hb⟩ := st_run (pre_bare (Γ := Γ) (H := H) (E := E) (.keygen, name.members) D) V
    by_contra hl
    simp only [St, hl] at hb
    generalize ((bare Γ H E (.keygen, name.members) D).run V).1 = c at kind hb
    cases c <;> first | exact hb.elim | cases kind
  obtain ⟨L₀, hL₀, a₀⟩ := exists_lockedAt lk
  have eL : π.key.view = L₀ := by
    rw [eU, eS]; exact Z.basic.lockView_eq natural G hp Z.luck hx hL₀ a₀
  have tv := Z.basic.locked natural G hp Z.luck coinSound hx lk
  obtain ⟨D', h', V₀, o₀, e₀, a₁, a₂, -⟩ := a₀.shape
  obtain ⟨U, hU⟩ := hL₀
  rw [hxv, e, e₀] at hU
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (D' = D ∧ h' = h) ∧ V₀ ++ [.shown o₀] ++ U = V := by simpa using hU
  rw [hxv, e] at tv
  have ec := clear_eq (H := H) (E := E) natural G ω₁ (.keygen, name.members) D' h'
  have flag (W : View p) := (congrArg Prod.snd (ec W)).trans
    (congrArg Prod.snd (skeleton_bare (H := H) (E := E) natural G ω₁ (.keygen, name.members) (.dealt D' h' :: W))).symm
  have tv : (clear Γ H E ω₁ (.keygen, name.members) D' h' fun i =>
    ((Task.keygen : Task p).keyPoly Γ H E ω₁ i).eval 0).True (V₀ ++ [.shown o₀] ++ U) := tv
  have l₁ := (flag (V₀ ++ [Event.shown o₀])).trans ((congrArg Prod.snd (skeleton_dealt _ D' h' _)).trans a₂)
  have l₂ := (flag V₀).trans ((congrArg Prod.snd (skeleton_dealt _ D' h' _)).trans a₁)
  obtain ⟨-, after⟩ := keygen_after (V₀ := V₀ ++ [Event.shown o₀]) (h := ⟨l₁, by rw [List.dropLast_concat]; exact l₂⟩)
  have em : materialOf ω₁ π.key =
      (walk (keyPrepare fun i => tapeClear ω₁ name.members D' h' (2944 + i)) (V₀ ++ [.shown o₀])).join := by
    simp only [materialOf, eL, e₀, eS]
  have fin : ((keyRest E (materialOf ω₁ π.key)).run U).1 = .store name.rho name.t fun c => (keyPoly Γ H E ω₁ name c).eval 0 := by
    rw [em]
    refine (congrArg Prod.fst (after U)).symm.trans ((congrArg Prod.fst (ec _)).trans ?_)
    rw [← e, hst]; rfl
  have tU : (keyRest E (materialOf ω₁ π.key)).True U := by
    have := tv.suffix
    have e₁ := congrArg Prod.fst (after [])
    rw [List.append_nil] at e₁
    rw [em]
    exact (congrArg (fun c : Plan Fq => c.True U) e₁).mp this
  cases hm : materialOf ω₁ π.key with
  | none => rw [hm, keyRest_none] at fin; cases fin
  | some mat =>
    have := L.key tr (by simp [hm])
    rw [this] at fin tU
    rcases keyRest_some E k.material U with ⟨-, c⟩ | ⟨-, c⟩ | ⟨_, -, c⟩ | ⟨o, o', rfl, c⟩ | c
    · rw [fin] at c; cases c
    · rw [fin] at c; cases c
    · rw [fin] at c; cases c
    · rw [fin] at c
      injection c with c₁ c₂ c₃
      have r := (keyRest_true E _ o o' tU).2.2
      have r' := Circuit.Main.generates.2 E k
      rw [r] at r'
      injection r' with r₁ r₂
      exact ⟨c₁.trans r₁, c₂.trans r₂, c₃⟩
    · rw [fin] at c; cases c
end Gyre.Adaptive
