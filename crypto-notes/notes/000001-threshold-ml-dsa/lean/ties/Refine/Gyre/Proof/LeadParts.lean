import Refine.Gyre.Proof.LeadPartsSum
/-! # coordinator.rs: parts of sums -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre
open gyre.coordinator (Coordinator Stage)

def groupOf (d : Party.Lead) : ℕ → List ℕ := d.request.group d.batch.f
def owedLen (d : Party.Lead) (i : ℕ) : ℕ :=
  ((d.request.blocks.filter fun b => b < 256 ∧ i ∈ groupOf d b).map (blockLen d.sums.length d.members.length)).sum
def owedBy (d : Party.Lead) (x : ℕ × Bytes) : Option (List Fq) :=
  if x.2.head? = some 2 ∧ x.2.length = 1 + Party.packedLen (owedLen d x.1) then Party.unpack x.2 1 (owedLen d x.1) else none
def gotOf (d : Party.Lead) (a : Party.Answers) : List (ℕ × List Fq) := a.filterMap fun x => (owedBy d x).map (x.1, ·)
def liars (d : Party.Lead) (a : Party.Answers) : List ℕ :=
  (a.filter fun x => owedBy d x = none ∧ x.2 ≠ [3] ∧ ¬ (d.log.length = 2 ∧ x.2.head? = some 11)).map (·.1)
def lacks (d e : Party.Lead) (a : Party.Answers) : List ℕ := e.request.blocks.filter fun b => ¬ ∀ i ∈ groupOf d b, i ∈ (gotOf d a).map (·.1)
def summed (d e : Party.Lead) (a : Party.Answers) : Party.Lead :=
  let add := partsAdd (groupOf d) d.sums.length d.members.length d.request.blocks (gotOf d a) e.request.blocks
  { e with sums := e.sums.mapIdx fun v s => s + add v }
/-- What follows the sums. -/
def afterParts (O : Party.Oracles) (k : List Fq → Engine.Plan Fq) (e : Party.Lead) (missing : List ℕ) : Party.Event × Party.Lead :=
  if e.present.length < e.task.who.T ∨ e.steady.length ≤ 2 * e.batch.f then e.fail
  else if e.Objected then { e with request := { e.request with blocks := missing } }.askAnswers
  else if missing = [] then e.announce O k
  else let e := { e with request := ⟨e.steady, missing⟩ }; e.send (4 :: e.request.bytes) [] .running
theorem parts_eq (O : Party.Oracles) (d : Party.Lead) (k a) : d.parts O k a =
    let e := (d.name (liars d a)).object O a
    if (∃ x ∈ a, owedBy d x = none ∧ x.2 = [3]) ∧ ¬ e.Objected then e.vote else afterParts O k (summed d e a) (lacks d e a) := by
  unfold Party.Lead.parts afterParts summed lacks liars gotOf owedBy owedLen partsAdd groupOf blockLen
  dsimp only

variable [ofRecord : OfRecord] [Ext] {O : Party.Oracles} {c : Coordinator} {d : Party.Lead}
theorem Firm.asked (hf : Firm O d) : Asked' d.members d.batch.f d.request := by
  have := hf.small; have := hf.active.length_le
  have h3 := hf.blocks.length_le
  simp only [Party.upTo, List.length_range'] at h3
  exact ⟨hf.active.1, hf.big.2.2.1, fun b hb => by have := List.mem_range'_1.1 (hf.blocks.2 b hb); omega, by omega, by omega⟩
theorem owedLen_eq (hf : Firm O d) (i : ℕ) : owedLen d i = owes (groupOf d) d.sums.length d.members.length i d.request.blocks := by
  unfold owedLen owes
  congr 2
  refine List.filter_congr fun b hb => ?_
  have := List.mem_range'_1.1 (hf.blocks.2 b hb); have := hf.small
  simp; omega
theorem head_is {b : List U8} (h : 0 < b.length) (x : U8) (n : Fin 256) (e : x.val = n.val) : b[0] = x ↔ (bytes b).head? = some n := by
  obtain _ | ⟨y, b⟩ := b
  · simp at h
  simp only [List.getElem_cons_zero, bytes, List.map_cons, List.head?_cons, Option.some.injEq, Fin.ext_iff, byte, ← e]
  exact ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
theorem owed_spec (hW : Words64) (hi : Mirrors c d) (hf : Firm O d) (p : U32) (b : Slice U8)
    (hb : 0 < b.val.length) : Coordinator.owed c p b ⦃ r => Option.Rel (fun v w => Holds v.val w) r (owedBy d (p.val, bytes b.val)) ⦄ := by
  unfold Coordinator.owed Coordinator.owed_loop
  have big := links_max hW
  have hok := hf.asked
  have e2 : nats c.request.blocks.val = d.request.blocks := hi.request.2
  have lb : c.request.blocks.val.length = d.request.blocks.length := by rw [← e2]; simp
  have lm := hi.count; have ls := hi.sums.length; have hn := hf.sums; have few := hf.small; have := hok.short
  have top := owes_le (G := groupOf d) (n := d.sums.length) (i := p.val) hf.blocks
  refine spec_bind (index_loop _ (fun k (x : Usize) => x.val = owes (groupOf d) d.sums.length d.members.length p.val (d.request.blocks.take k))
    (fun x : Usize => x.val = owedLen d p.val) _ _ _ (by simp) (by simp [owes]) ?_ ?_) fun n en => ?_
  · intro k it it' x hk e hx
    have hk : k.val < d.request.blocks.length := by simpa [lb] using hk
    simp only [Coordinator.owed_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    have eb : y.val = d.request.blocks[k.val] := by rw [hy, ← nats_get _ (by omega)]; simp [e2]
    have rb := hok.blocks _ (List.getElem_mem hk)
    have hbn : y.val * c.sums.len.val < 2 ^ 32 := by
      have : y.val * c.sums.len.val ≤ 128 * 2 ^ 23 := Nat.mul_le_mul (by omega) (by simp; omega)
      omega
    refine spec_bind (block_any ⟨c.request.active, c.request.blocks⟩ d.request hi.request y c.members.len c.shape.f c.sums.len
      (by omega) (hi.batch.f ▸ hok.f) (by omega) (by simp; omega) hbn) fun at' ⟨a1, a2, a3⟩ => spec_bind (place_in _ p) fun i hin => ?_
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, lm, ls, eb, hi.batch.f] at a1 a2 a3
    have nx := owes_concat (groupOf d) d.sums.length d.members.length p.val (d.request.blocks.take k.val) d.request.blocks[k.val]
    have up := owes_take (G := groupOf d) (n := d.sums.length) (m := d.members.length) (i := p.val) (l := d.request.blocks) (k.val + 1)
    rw [← take_next _ hk] at nx
    rw [a3] at hin
    have le := block_le d.sums.length d.members.length d.request.blocks[k.val]
    split
    · rename_i g
      rw [if_pos (show p.val ∈ groupOf d _ from hin.1 g), blockLen, ← a1, ← a2] at nx
      step as ⟨i5, h5⟩
      step as ⟨x', hx'⟩
      exact ⟨_, rfl, by omega⟩
    · rename_i g
      rw [if_neg (show p.val ∉ groupOf d _ from fun m => g (hin.2 m))] at nx
      exact (spec_ok _).2 ⟨_, rfl, by omega⟩
  · intro it it' x e hx
    simp only [Coordinator.owed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hx, owedLen_eq hf, List.take_of_length_le (by simp [lb])]⟩
  rw [owedLen_eq hf] at en
  refine spec_bind (slice_get b 0#usize hb) fun x hx => ?_
  have hd := head_is hb message.PARTS 2 (by unfold message.PARTS; rfl)
  unfold owedBy
  rw [owedLen_eq hf, ← en]
  split
  · rename_i g
    step as ⟨i3, h3⟩
    have : Party.packedLen n.val ≤ 2 ^ 30 := by unfold Party.packedLen; omega
    step as ⟨i4, h4⟩
    split
    · rename_i g2
      rw [if_pos ⟨hd.1 (hx ▸ g), by have := congrArg UScalar.val g2; simp at this ⊢; omega⟩]
      exact unpack_spec b 1#usize n (by omega)
    · rename_i g2
      rw [if_neg fun m => g2 (UScalar.eq_of_val_eq (by have := m.2; simp at this ⊢; omega))]
      exact (spec_ok _).2 .none
  · rename_i g
    rw [if_neg fun m => g (hx ▸ hd.2 m.1)]
    exact (spec_ok _).2 .none
theorem answers_loop (hW : Words64) (hi : Mirrors c d) (hf : Firm O d) {a}
    (ha : Ans d (said a.val)) : Coordinator.parts_loop0 ⟨0#usize, a.len⟩ c a (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) false
      ⦃ c' parties parts complaint => Mirrors c' (d.name (liars d (said a.val))) ∧ Keeps c c' ∧ Got parties parts (gotOf d (said a.val)) ∧
        (complaint = true ↔ ∃ x ∈ said a.val, owedBy d x = none ∧ x.2 = [3]) ⦄ := by
  unfold Coordinator.parts_loop0
  have big := links_max hW
  have la : (said a.val).length = a.val.length := List.length_map _
  have few : a.val.length ≤ 128 := by have := ha.1.length_le; have := hf.small; simp only [List.length_map, la] at *; omega
  refine index_loop _ (fun k (x : Coordinator × alloc.vec.Vec U32 × alloc.vec.Vec (alloc.vec.Vec U32) × Bool) =>
    Mirrors x.1 (d.name (liars d ((said a.val).take k))) ∧ Keeps c x.1 ∧ Got x.2.1 x.2.2.1 (gotOf d ((said a.val).take k)) ∧
    (x.2.2.2 = true ↔ ∃ y ∈ (said a.val).take k, owedBy d y = none ∧ y.2 = [3])) _ _ _ _ (by simp)
    ⟨hi, .refl c, ⟨rfl, .nil⟩, by simp⟩ ?_ ?_
  · rintro k it it' ⟨x, ps, vs, cp⟩ hk e ⟨h1, h2, h3, h4⟩
    have hk : k.val < a.val.length := by simpa using hk
    dsimp only at h1 h2 h3 h4
    simp only [Coordinator.parts_loop0.body, e, bind_tc_ok]
    refine spec_bind (slice_get a k hk) fun ⟨p, b⟩ e1 => spec_bind (slice_get a k hk) fun y e2 => ?_
    obtain rfl : y = (p, b) := e2.trans e1.symm
    simp only [Std.uncurry_apply_pair]
    obtain ⟨A, z, -, tA, tk, -, -, ez, lA⟩ := split_at (said a.val) (la ▸ hk)
    have hz : z ∈ said a.val := ez ▸ List.getElem_mem _
    obtain rfl : z = (p.val, bytes b.val) := by rw [← ez]; simp [said, ← e1]
    rw [tA] at h1 h3 h4; rw [tk]
    have pos : 0 < b.val.length := by have := List.length_pos_iff.2 (ha.2 _ hz).1; simpa using this
    have mem := hf.members.2 _ (ha.1.2 _ (List.mem_map_of_mem (f := (·.1)) hz))
    have lg : (gotOf d A).length ≤ 128 := (List.length_filterMap_le ..).trans (by omega)
    refine spec_bind (owed_spec hW h1 (hf.name _) p b.deref (by rwa [deref_val])) fun o ho => ?_
    rw [deref_val] at ho
    change Option.Rel _ o (owedBy d _) at ho
    generalize eo : owedBy d (p.val, bytes b.val) = w at ho
    cases ho
    · rename_i v w hv
      have := h3.what.length_eq; have := congrArg List.length h3.who
      refine spec_bind (vec_push _ _ (by simp at *; omega)) fun ps' e3 => spec_bind (vec_push _ _ (by omega)) fun vs' e4 =>
        (spec_ok _).2 ⟨_, rfl, ?_, h2, ⟨?_, ?_⟩, ?_⟩
      · simpa [liars, List.filter_append, eo] using h1
      · simpa [gotOf, List.filterMap_append, eo, e3, nats] using h3.who
      · simp only [gotOf, List.filterMap_append, List.filterMap_cons, eo, e4]
        exact List.rel_append h3.what (.cons hv .nil)
      · simpa [eo] using h4
    · have g3 : Got ps vs (gotOf d (A ++ [(p.val, bytes b.val)])) := by simpa [gotOf, List.filterMap_append, eo] using h3
      have h3' := head_is pos message.COMPLAINT 3 (by unfold message.COMPLAINT; rfl)
      have h11 := head_is pos message.OBJECT 11 (by unfold message.OBJECT; rfl)
      have three : bytes b.val = [3] ↔ b.val.length = 1 ∧ (bytes b.val).head? = some 3 := by
        rw [← bytes_length]; generalize bytes b.val = l
        obtain _ | ⟨y, _ | _⟩ := l <;> simp
      have rest (no : bytes b.val ≠ [3]) : (if x.log.len = 2#usize then do
            let i ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) b 0#usize
            if i = message.OBJECT then ok (cont (it', x, ps, vs, cp)) else do
              let y ← Coordinator.name x p
              ok (cont (it', y, ps, vs, cp))
          else do
            let y ← Coordinator.name x p
            ok (cont (it', y, ps, vs, cp)) : Result (ControlFlow _ (Coordinator × alloc.vec.Vec U32 × alloc.vec.Vec (alloc.vec.Vec U32) × Bool))) ⦃ r =>
          ∃ s, r = cont (it', s) ∧ Mirrors s.1 (d.name (liars d (A ++ [(p.val, bytes b.val)]))) ∧ Keeps c s.1 ∧
            Got s.2.1 s.2.2.1 (gotOf d (A ++ [(p.val, bytes b.val)])) ∧
            (s.2.2.2 = true ↔ ∃ y ∈ A ++ [(p.val, bytes b.val)], owedBy d y = none ∧ y.2 = [3]) ⦄ := by
        have g4 : cp = true ↔ ∃ y ∈ A ++ [(p.val, bytes b.val)], owedBy d y = none ∧ y.2 = [3] := by simpa [no] using h4
        have ll : x.log.len = 2#usize ↔ d.log.length = 2 := by
          have : x.log.val.length = d.log.length := h1.length
          exact ⟨fun m => by have := congrArg UScalar.val m; simp at this; omega, fun m => UScalar.eq_of_val_eq (by simp; omega)⟩
        have named (m : ¬ (d.log.length = 2 ∧ (bytes b.val).head? = some 11)) := spec_mono (name_spec h1 (hf.name _) p mem)
          (P₁ := fun y => Mirrors y (d.name (liars d (A ++ [(p.val, bytes b.val)]))) ∧ Keeps c y) fun y hy =>
            ⟨by
              have := hy.1
              rw [name_append] at this
              rw [liars, List.filter_append, List.filter_cons_of_pos (by exact decide_eq_true ⟨eo, no, m⟩), List.map_append]
              exact this, h2.trans hy.2⟩
        split
        · rename_i g
          refine spec_bind (vec_get b 0#usize pos) fun i ei => ?_
          split
          · rename_i g2
            exact (spec_ok _).2 ⟨_, rfl, by simpa [liars, List.filter_append, ll.1 g, h11.1 (ei ▸ g2)] using h1, h2, g3, g4⟩
          · rename_i g2
            exact spec_bind (named fun m => g2 (ei ▸ h11.2 m.2)) fun y hy => (spec_ok _).2 ⟨_, rfl, hy.1, hy.2, g3, g4⟩
        · rename_i g
          exact spec_bind (named fun m => g (ll.2 m.1)) fun y hy => (spec_ok _).2 ⟨_, rfl, hy.1, hy.2, g3, g4⟩
      dsimp only
      split
      · rename_i g
        have g : b.val.length = 1 := by simpa using congrArg UScalar.val g
        refine spec_bind (vec_get b 0#usize pos) fun i ei => ?_
        split
        · rename_i g2
          have y := three.2 ⟨g, h3'.1 (ei ▸ g2)⟩
          exact (spec_ok _).2 ⟨_, rfl, by simpa [liars, List.filter_append, y] using h1, h2, g3, by simp [← y, eo]⟩
        · rename_i g2
          exact rest fun m => g2 (ei ▸ h3'.2 (three.1 m).2)
      · rename_i g
        exact rest fun m => g (UScalar.eq_of_val_eq (by simp [(three.1 m).1]))
  · rintro it it' ⟨x, ps, vs, cp⟩ e h
    simp only [Coordinator.parts_loop0.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [la])] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- The end of a round, once the parts are added. -/
theorem after_done (hW : Words64) (hN : Announces O) (hi : Mirrors c d) (ho : Open O d) (hp : Prog c d) (hs : Summing c.stage) {v k}
    (he : d.plan = .sum v k) (hl : d.log.length < 2 ^ 57) (late : Past c → 3 ≤ d.log.length) (missing : alloc.vec.Vec U32)
    (hm : Among (nats missing.val) (Party.upTo d.members.length)) (b : Bool) (hb : b = true ↔ d.Objected) :
    (do let v1 ← Coordinator.present c
        if v1.len < c.task.committee.t then Coordinator.fail c else do
        let v2 ← Coordinator.steady c
        let i5 ← 2#usize * c.shape.f
        if v2.len ≤ i5 then Coordinator.fail c
        else if b then Coordinator.ask_answers { c with request := { c.request with blocks := missing } } else do
          let e ← alloc.vec.Vec.is_empty Global missing
          if e then Coordinator.announce c else do
            let v3 ← Coordinator.steady c
            let y ← lift (Array.to_slice (Array.make 1#usize [message.AGAIN] : Array U8 1#usize))
            let r ← links.Request.put ⟨v3, missing⟩ (alloc.slice.Slice.into_vec y)
            Coordinator.send { c with request := ⟨v3, missing⟩ } r (alloc.vec.Vec.new _) c.stage)
      ⦃ e c' => Done O (afterParts O k d (nats missing.val)) e c' ⦄ := by
  have big := links_max hW
  have hf := ho.toFirm
  have run : d.mode = .running := by rw [← hi.mode]; rcases hs with e | e | e <;> rw [e] <;> rfl
  have ht := ho.tested (by rw [run]; nofun)
  have := hf.big; have ef := hi.batch.f
  refine spec_bind (present_spec hi hf) fun v1 e1 => ?_
  have l1 : v1.val.length = d.present.length := by rw [← e1]; simp
  split
  · rename_i g
    rw [afterParts, if_pos (.inl (by rw [← l1, ← hi.T]; simpa [UScalar.lt_equiv] using g))]
    exact fail_done hi hf
  rename_i g1
  refine spec_bind (steady_spec hi hf) fun v2 e2 => ?_
  have l2 : v2.val.length = d.steady.length := by rw [← e2]; simp
  step as ⟨i5, h5⟩
  split
  · rename_i g
    have : v2.val.length ≤ i5.val := by simpa [UScalar.le_equiv] using g
    rw [afterParts, if_pos (.inr (by omega))]
    exact fail_done hi hf
  rename_i g2
  have g1 : ¬ d.present.length < d.task.who.T := by rw [← l1, ← hi.T]; simpa [UScalar.lt_equiv] using g1
  have g2 : 2 * d.batch.f < d.steady.length := by
    have : ¬ v2.val.length ≤ i5.val := by simpa [UScalar.le_equiv] using g2
    omega
  have no : ¬ (d.present.length < d.task.who.T ∨ d.steady.length ≤ 2 * d.batch.f) := by omega
  split
  · rename_i g
    rw [afterParts, if_neg no, if_pos (hb.1 g)]
    have two := (hb.1 g).1
    have pr : c.stage = .Products := by
      by_contra n
      have := late (by rcases hs with e | e | e <;> simp [Past, e] at n ⊢)
      omega
    refine spec_mono (ask_answers_spec hW (d := { d with request := { d.request with blocks := nats missing.val } })
      { hi with request := ⟨hi.request.1, rfl⟩ } { hf with blocks := hm } hl) fun ⟨e, c'⟩ ⟨q1, q2, q3, q4⟩ => ⟨q1 ▸ trivial, q2, ?_, ?_⟩
    · exact Firm.sends (d := { d with request := { d.request with blocks := nats missing.val } }) { hf with blocks := hm } ho.side ho.noGifts ht
        nofun nofun (.inl rfl) (.inl ho.tagged) (by simp [Summing, q4]) (by simp [Asking, q4])
    · unfold Prog at hp ⊢
      rw [q3, q4]; rw [pr] at hp
      exact .inr hp
  rename_i g0
  step as ⟨e, he'⟩
  split
  · rename_i g
    rw [afterParts, if_neg no, if_neg fun m => g0 (hb.2 m), if_pos (by simpa [he', nats] using g)]
    exact hN c d v k hi ho hp hs he g2 hl
  rename_i g
  rw [afterParts, if_neg no, if_neg fun m => g0 (hb.2 m), if_neg (by simpa [he', nats] using g)]
  refine spec_bind (steady_spec hi hf) fun v3 e3 => ?_
  simp only [lift, bind_tc_ok]
  have s1 := hf.steady.length_le; have s2 := hm.length_le; have := hf.small
  simp only [Party.upTo, List.length_range'] at s2
  refine spec_bind (request_put_spec ⟨v3, missing⟩ ⟨d.steady, nats missing.val⟩ ⟨e3, rfl⟩ _ (by
    have : (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 1#usize [message.AGAIN] : Array U8 1#usize))).val.length = 1 := rfl
    dsimp only; omega)) fun r er => ?_
  have hf' : Firm O { d with request := ⟨d.steady, nats missing.val⟩ } := { hf with active := hf.steady, blocks := hm }
  refine spec_mono (send_spec (c := { c with request := ⟨v3, missing⟩ }) (d := { d with request := ⟨d.steady, nats missing.val⟩ }) { hi with request := ⟨e3, rfl⟩ } hl hW r _ c.stage)
    fun ⟨e, c'⟩ ⟨q1, q2, q3, q4⟩ => ?_
  have er' : bytes r.val = 4 :: Party.Request.bytes ⟨d.steady, nats missing.val⟩ := by
    rw [er, byte_message]; unfold message.AGAIN; rfl
  rw [er', hi.mode, run] at q2
  refine ⟨q1 ▸ trivial, q2, hf'.sends ho.side ho.noGifts ht nofun nofun (.inl rfl) (.inl ho.tagged) (fun _ => g2) fun m => ?_, ?_⟩
  · have := m.1; rw [q4] at this; rcases hs with e | e | e <;> rw [e] at this <;> cases this
  · unfold Prog at hp ⊢
    rw [q3, q4]; exact hp
theorem parts_done (hW : Words64) (hA : Answers O) (hN : Announces O) {a} (h : Takes O c d a) (hs : Summing c.stage) {v k}
    (hp : d.plan = .sum v k) : Coordinator.parts c a ⦃ e c' => Done O (d.parts O k (said a.val)) e c' ⦄ := by
  unfold Coordinator.parts
  rw [parts_eq, parts_loop_same]
  have hf := h.starts.toFirm
  refine spec_bind (answers_loop hW h.is hf h.starts.ans) fun ⟨c1, ps, vs, cp⟩ ⟨m1, k1, got, hcp⟩ => ?_
  have o1 := h.starts.toOpen.name (liars d (said a.val))
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (objections_spec hW hA m1 o1.toFirm a h.starts.ans h.starts.none) fun ⟨ob, c2⟩ ⟨m2, k2, hob⟩ => ?_
  have o2 := o1.object (a := said a.val) h.starts.ans h.starts.none
  have fl := (o1.toFirm.object (a := said a.val) h.starts.ans h.starts.none).2
  simp only [Std.uncurry_apply_pair]
  generalize (d.name (liars d (said a.val))).object O (said a.val) = e at m2 hob o2 fl
  have kk := k1.trans k2
  have len : e.log.length = d.log.length := fl.length
  have same : e.request = d.request ∧ e.sums = d.sums ∧ e.members = d.members ∧ e.batch = d.batch ∧ node e = node d := by
    rw [fl.rest]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s1, s2, s3, s4, s5⟩ := same
  have hl : e.log.length < 2 ^ 57 := len ▸ h.room.log
  have run : e.mode ≠ .dealing := by rw [← m2.mode, kk.2]; rcases hs with e | e | e <;> rw [e] <;> nofun
  have sub : ((gotOf d (said a.val)).map (·.1)).Sublist ((said a.val).map (·.1)) := by
    generalize said a.val = l
    induction l with
    | nil => exact .slnil
    | cons x l ih => unfold gotOf at *; rw [List.filterMap_cons]; cases owedBy d x; exacts [ih.cons _, ih.cons_cons _]
  have sums (ob' : Bool) (hb : ob' = true ↔ e.Objected) {f : deal.Shape → alloc.vec.Vec U32 → alloc.vec.Vec U32 → Result (coordinator.Event × Coordinator)} (hf' : ∀ s missing, f c2.shape s missing = (do
        let v1 ← Coordinator.present { c2 with sums := s }
        if v1.len < c2.task.committee.t then Coordinator.fail { c2 with sums := s } else do
        let v2 ← Coordinator.steady { c2 with sums := s }
        let i5 ← 2#usize * c2.shape.f
        if v2.len ≤ i5 then Coordinator.fail { c2 with sums := s }
        else if ob' then Coordinator.ask_answers { c2 with sums := s, request := { c2.request with blocks := missing } } else do
          let e ← alloc.vec.Vec.is_empty Global missing
          if e then Coordinator.announce { c2 with sums := s } else do
            let v3 ← Coordinator.steady { c2 with sums := s }
            let y ← lift (Array.to_slice (Array.make 1#usize [message.AGAIN] : Array U8 1#usize))
            let r ← links.Request.put ⟨v3, missing⟩ (alloc.slice.Slice.into_vec y)
            Coordinator.send { c2 with sums := s, request := ⟨v3, missing⟩ } r (alloc.vec.Vec.new _) c2.stage)) :
      (do let read ← alloc.vec.from_elem core.clone.CloneUsize 0#usize ps.len
          let (s, v, missing) ← Coordinator.parts_loop1 ⟨0#usize, c2.request.blocks.len⟩ c2.shape c2.members c2.sums c2.request.active
            c2.request.blocks ps vs read (alloc.vec.Vec.new U32)
          f s v missing) ⦃ ev c' => Done O (afterParts O k (summed d e (said a.val)) (lacks d e (said a.val))) ev c' ⦄ := by
    step as ⟨read, hr⟩
    have ef : c2.shape.f.val = d.batch.f := s4 ▸ m2.batch.f
    refine spec_bind (blocks_loop hW c2.shape c2.members c2.sums _ _ ps vs read (q := d.request) (s1 ▸ m2.request) (ef ▸ hf.asked)
      (s3 ▸ m2.members) hf.blocks hf.small got (h.starts.ans.1.nodup.sublist sub) ?_ (holds_iff.1 (s2 ▸ m2.sums)) hf.sums fun x hx => ?_)
      fun ⟨sh, s, missing⟩ ⟨q1, q2, q3⟩ => ?_
    · have := congrArg List.length got.who
      unfold ReadAt; rw [hr, List.map_const']; simp [nats] at this ⊢; simp [this]
    · obtain ⟨y, -, hy⟩ := List.mem_filterMap.1 hx
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hy
      unfold owedBy at hw
      split at hw
      · rw [(Party.unpack_some hw).1, owedLen_eq hf, ef]; rfl
      · cases hw
    simp only [Std.uncurry_apply_pair]
    subst q1
    rw [hf', ef] at *
    have lk : nats missing.val = lacks d e (said a.val) := by rw [q2, lacks, s1]; rfl
    have ls : (summed d e (said a.val)).sums.length = e.sums.length := List.length_mapIdx
    rw [← lk]
    refine after_done (c := { c2 with sums := s }) (d := summed d e (said a.val)) hW hN { m2 with sums := holds_iff.2 ?_ } { o2 with sums := ls ▸ o2.sums }
      ((h.prog.keeps kk s5).keeps ⟨rfl, rfl⟩ (by unfold node; rw [ls]; rfl)) (kk.2 ▸ hs) (v := v) (congrArg Node.plan s5 |>.trans hp) hl
      (fun m => len ▸ h.starts.locked (by unfold Past at *; rwa [← kk.2, ← kk.task])) missing
      (by rw [q2]; exact s3 ▸ hf.blocks.sub List.filter_sublist) ob' hb
    rw [ls, s2]
    refine q3.congr fun t ht => ?_
    simp only [summed, s1, s2, List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem ht]; rfl
  by_cases g : (∃ x ∈ said a.val, owedBy d x = none ∧ x.2 = [3]) ∧ ¬ e.Objected
  · rw [if_pos g, if_pos (hcp.2 g.1), if_neg fun m => g.2 (hob.1 m)]
    exact vote_done m2 o2.toFirm o2.side o2.noGifts (o2.tested run) hl hW
  rw [if_neg g]
  cases cp
  · rw [if_neg Bool.false_ne_true]
    refine sums ob hob ?_
    exact fun _ _ => rfl
  obtain rfl : ob = true := hob.2 (not_not.1 fun m => g ⟨hcp.1 rfl, m⟩)
  rw [if_pos rfl, if_pos rfl]
  refine sums true hob ?_
  exact fun _ _ => rfl
end Refine.Gyre
