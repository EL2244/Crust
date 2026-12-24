import Sylvanite.Proof.Impl.ReduceForgerHashSteps
/-! forger.rs: these steps keep the invariant. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce ENNReal

namespace Sylvanite.Impl.Forger
open Final Cost Scheme Trie Table Hash Hashes
variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ℝ≥0∞} {K : ClientCode cx S L X E ε} {u : U128} {s : forger.St}

theorem IsCall.hash {m} (h : IsCall 1#u8 m) : ∃ b, ofMsg m = [b] ∧ b.length < 2 ^ 30 := by
  obtain ⟨b | q, h1, h2⟩ := h
  · exact ⟨b, (Prod.mk.inj h2).2.symm, h1⟩
  · have := (Prod.mk.inj h2).1
    rcases q with (_ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> cases this

theorem num_unnum {b : Bytes} (h : b.length = 16) : unnum b < 2 ^ 128 ∧ num (unnum b) = b := by
  have d : ∀ x ∈ b.map BitVec.toNat, x < 256 := by
    simp only [List.mem_map]; rintro _ ⟨a, -, rfl⟩; exact a.isLt
  refine ⟨by simpa [unnum, h] using Nat.ofDigits_lt_base_pow_length (by norm_num) d, ?_⟩
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => BitVec.eq_of_toNat_eq ?_
  simp only [num, unnum, List.getElem_map, List.getElem_range, BitVec.toNat_ofNat]
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by norm_num) _ d, List.drop_eq_getElem_cons (by simpa using h2),
    Nat.ofDigits_cons]
  simp [Nat.mod_eq_of_lt b[i].isLt]

theorem keeps_forged {f} (hf : s.forgery = some f) (op) : Keeps K u (.Ready s) op := by
  intro c m w O _ hs hi
  have hs : StWf K c s := hs
  by_cases h : op = 255#u8
  · subst h
    obtain ⟨⟨i, t, x, y, v, e, li, lt, r⟩, b⟩ := hs.forgery f hf
    refine WP.spec_mono (step_first O u hf e m w) ?_
    rintro _ ⟨a, rfl, ha⟩
    have := b.1
    rw [e] at this
    refine ⟨⟨hs, ⟨i, t, x, y, v, e, li, lt, r⟩, b⟩, rfl, by rw [ha]; exact li, ?_⟩
    simp only [ha, size, List.map, List.sum_cons, List.sum_nil, li]
    simp at this; omega
  · have hm : op = 1#u8 → ∃ b, ofMsg m = [b] := by
      rintro rfl
      obtain ⟨b, e, -⟩ := IsCall.hash (hi.resolve_right h)
      exact ⟨b, e⟩
    refine WP.spec_mono (step_forged O u hf op m w h hm) ?_
    rintro _ ⟨a, rfl, ha⟩
    refine ⟨hs.mono (Nat.le_add_right ..), ?_⟩
    have : size (ofMsg a) ≤ 137 := by
      rw [ha]; split
      · simp [size, length_blk]
      · decide
    exact ⟨by omega, fun e => absurd e h, fun _ => this⟩

theorem keeps_hash : Keeps K u (.Ready s) 1#u8 := by
  cases hf : s.forgery with
  | some f => exact keeps_forged hf _
  | none =>
    intro c m w O _ hs hi
    have hs : StWf K c s := hs
    obtain ⟨b, e, lb⟩ := IsCall.hash (hi.resolve_right (by decide))
    refine WP.spec_mono (step_hash K O u hf hs.keys.names m w e) ?_
    rintro _ (⟨⟨a, rfl, ha⟩, -⟩ | ⟨nm, t, x, i, m', q, -, hn, l, rfl, h1, h2⟩)
    · have : size (ofMsg a) ≤ 137 := by simp [ha, size, length_blk]
      exact ⟨hs, by omega, fun e => absurd e (by decide), fun _ => this⟩
    · have li : (bv i).length = 16 := by simpa using hs.keys.names _ _ hn
      have ly : ((blk136 (O b)).take num(digestBytes)).length = num(digestBytes) := by simp [length_blk]
      refine ⟨⟨hs, _, _, _, _, _, h1, li, by omega, by omega, ly, length_blk _⟩, by simp [rank], rfl, ?_,
        ⟨.check (unnum (bv i)) t x _, by rw [h2, srvMsg, (num_unnum li).2]; rfl,
          .inr ⟨rfl, _, _, _, _, rfl, (num_unnum li).1, by rwa [e], ly⟩⟩, trivial⟩
      simp only [load, h1, e, size, List.map, List.sum_cons, List.sum_nil, li, ly, length_blk, if_true]
      omega

theorem keeps_end : Keeps K u (.Ready s) 255#u8 := by
  cases hf : s.forgery with
  | some f => exact keeps_forged hf _
  | none =>
    intro c m w O _ hs _
    rw [step_none O u hf]
    exact (WP.spec_ok _).2 ⟨hs, by simp [ofMsg, size], fun _ => rfl, fun e => absurd e (by decide)⟩

theorem StWf.pay {c f p k x y n} (hs : StWf K c s) (h : Paid s.fun f p k x y n) (hn : n < 1024 * c)
    (lx : x.length < 65535) (ly : y.length = num(digestBytes)) : StWf K c { s with «fun» := f } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := hs.ok
  obtain ⟨n', e1, e2⟩ := h.paid
  obtain ⟨r, e3, e4⟩ := h.found
  refine { hs with
    ok := ⟨a1, a2, a3, a4, a5, h.table ▸ a6, h.ok⟩, table := h.table ▸ hs.table
    paid := fun b z hz => ?_, found := fun b z hz => ?_ }
  · rw [e2] at hz; split at hz
    · cases hz; omega
    · exact hs.paid _ _ hz
  · rw [e4] at hz; split at hz
    · cases hz; exact ⟨x, y, e3, lx, ly⟩
    · exact hs.found _ _ hz

theorem paid_lt {c p} (hs : StWf K c s) (h : at0 s.fun.paid p < at0 s.book.cnt p * S.nOut) :
    at0 s.fun.paid p < 1024 * c :=
  h.trans_le ((Nat.mul_le_mul (at0_le hs.cnt) K.nOut.2).trans_eq (Nat.mul_comm ..))

theorem keeps_checked (m op) : Keeps K u (.Checked s m) op := by
  rintro c ans w O hc ⟨hs, i, t, x, y, v, e, li, lt, lx, ly, lv⟩ hi
  refine WP.spec_mono (step_checked K O u hs hc m ans op w e li hi) fun o h => ?_
  have sz : ∀ {a : RMsg}, ofMsg a = [v] → size (ofMsg a) ≤ 2 ^ 27 ∧ size (ofMsg a) ≤ 137 := fun h => by
    simp [h, size, lv]
  have pa : ∀ {k v' : alloc.vec.Vec U8} {s'}, bv k = i ++ num t.length ++ t ++ x → bv v' = v →
      (v'.length = 136 ∧ k.length < 2 ^ 31 + 32) ∧
      Next u op ans (.Checked s m) (.Patch s' k v', .Draw num(digestWords)#usize false) := fun {k v' _} h1 h2 => by
    have l1 : k.length = 32 + t.length + x.length := by
      have := congrArg List.length h1; simp [li] at this; simp [this]; omega
    have l2 : v'.length = 136 := by simpa [lv] using congrArg List.length h2
    refine ⟨⟨l2, by omega⟩, by simp [rank], trivial, ?_, rfl, rfl⟩
    simp only [load, e, size, List.map, List.sum_cons, List.sum_nil, l1]; omega
  cases h with
  | no _ h => obtain ⟨a, rfl, ha⟩ := h; exact ⟨hs, sz ha⟩
  | forge _ h1 h2 _ h =>
    obtain ⟨a, rfl, ha⟩ := h
    refine ⟨{ hs with forgery := ?_ }, sz ha⟩
    rintro _ ⟨⟩
    exact ⟨⟨i, t, x, y, v, e, li, lt, lx, ly, lv⟩, by rw [Brief, e]; exact ⟨h1, h2⟩⟩
  | free _ _ _ h1 h2 => exact ⟨⟨hs, (pa (s' := s) h1 h2).1⟩, (pa h1 h2).2⟩
  | pay _ l _ _ _ n h1 h2 h => exact ⟨⟨hs.pay h (paid_lt hs n) l ly, (pa (s' := s) h1 h2).1⟩, (pa h1 h2).2⟩

theorem keeps_patch (k v op) : Keeps K u (.Patch s k v) op := by
  rintro c m w O - ⟨hs, lv, -⟩ hi
  refine WP.spec_mono (step_patch K O u hs k v lv op m w hi) ?_
  rintro _ ⟨t, y, ly, h, -, a, rfl, ha⟩
  have : size (ofMsg a) ≤ 137 := by simp [ha, size, ly, show v.val.length = 136 from lv]
  exact ⟨h, by omega, this⟩

theorem keeps_last (f op) : Keeps K u (.Last s f) op := by
  rintro c m w O - ⟨hs, ⟨i, t, x, y, v, e, li, lt, -, ly, -⟩, b1, b2⟩ -
  rw [e] at b1 b2
  replace b1 : t.length < 65535 := b1
  replace b2 : x.length < 65535 := b2
  refine WP.spec_mono (step_last O u f e li lt op m w) ?_
  rintro _ ⟨p, n, r, rfl, h1, h2, h3⟩
  refine ⟨⟨hs, ?_⟩, rfl, by simp [h3, size, ly]; omega, ?_⟩
  · have := congrArg List.length h1; simp [li] at this; simp [this]; omega
  · unfold at0 at h2
    cases g : lookB s.fun.paid (bv p) with
    | none => exact .inl (by simpa [g] using h2)
    | some z => exact .inr ⟨_, g.trans (congrArg _ (UScalar.eq_of_val_eq (by simpa [g] using h2.symm)))⟩

theorem keeps_rest (p n op) : Keeps K u (.Rest s p n) op := by
  rintro c m w O - ⟨hs, lp⟩ -
  refine WP.spec_mono (step_rest O u p n (by omega) op m w) ?_
  rintro _ ⟨n', r, rfl, -, -, h | ⟨h, b, g⟩⟩
  · exact ⟨⟨hs, lp⟩, by simp [h, size], .inl h⟩
  · obtain ⟨x, y, e, lx, ly⟩ := hs.found _ _ g
    exact ⟨⟨hs, lp⟩, by simp [e, size, ly]; omega, .inr h⟩

end Sylvanite.Impl.Forger
