import OutsideTables.Witness.Controls.Order

/-! # Controls: marks, closing, Take, salts and Respond -/
noncomputable section
namespace OutsideTables.Controls
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open MoulinTables (Name Item Position Fp KeyTest statistic)
open MoulinTables.Witness (Steady)
variable {H : Bytes → Out} {key : Key} {m m' : Bytes} {c c' : Chal}
attribute [local irreducible] after filed drawn joined taken restarted stored noted left marked listed masking answering Memory.saw Memory.num Memory.out Memory.ok
attribute [local simp] Nat.pair_eq_pair freed Book.In Book.listing Book.setOf Listing.items Listing.at letsBy Book.Lets has_attempt has_kit has_coin batch named

/-- The value `c s₁ - c' s₁` modulo `q`. -/
def keyShift (key : Key) (c c' : Chal) : Vec 5 Fq := modq (scale c key.2.1) - modq (scale c' key.2.1)
/-- A list of one position, up to the ask for its release, on the number that shows as the `k`-th. -/
def single {p : Profile} (j : p.Holder) (n : Name) (m : Bytes) (a κ : Name) (k : ℕ) : Steps p :=
  listing j n m [(a, κ)] ++ (fun _ => .mask j n 0) :: testing j n 0 k
/-- Attempt 0 is asked for under the message `m`, and after `mid` under `m'`, with another coin and kit. -/
def again (m m' : Bytes) (mid : Steps (few 1 1)) : Steps (few 1 1) := single 0 (nm 0) m (nm 0) (nm 0) 0 ++ (mid ++ single 0 (nm 1) m' (nm 0) (nm 1) 1)
/-- Two releases differ by the shift of the key. -/
def Leaks (key : Key) (c c' : Chal) {p : Profile} (o : Memory p × Book p) (_ : Vault p) : Prop := ∀ z z', o.1.outs = [some z, some z'] → z - z' = keyShift key c c'
def Twice {p : Profile} (o : Memory p × Book p) (_ : Vault p) : Prop := ∃ z z', o.1.outs = [some z, some z']
theorem leaks {p : Profile} {V : Vault p} {x x' : Position} {v v' z z'} {o : Memory p × Book p} {V'} (h : z = shown key V c x v)
    (h' : z' = shown key V c' x' v') (e : x'.attempt = x.attempt) (ho : o.1.outs = [z, z']) : Leaks key c c' o V' := fun a a' g => by
  rw [ho, List.cons.injEq, List.cons.injEq] at g
  exact two_shown e (h.symm.trans g.1) (h'.symm.trans g.2.1)

/-- Control: let Take not ask for a live batch. With one honest helper, one holder, a key that passes its test and a fixed hash that gives two messages the admitted
challenges `c` and `c'`, a second Take frees the answered attempt. Two releases then differ by `c s₁ - c' s₁`, and some end of the run has both. -/
theorem live_needed (hk : KeyTest key.2) (hc : Steady H key m c) (hc' : Steady H key m' c') : Bounded (p := few 1 1) ∅ ∅ ∧
    Shows (some .live) ∅ 2 H key (stock univ 0 ++ again m m' [fun _ => .take 0 0 0 0]) (Leaks key c c') Twice := by
  refine ⟨alone, from_stock hk (by simp) fun V B h => ?_⟩
  obtain ⟨k, hd, ho, hm, ⟨ht, hs⟩, -, e₁, e₂, e₃, -, e₄⟩ := h
  simp only [again, single, listing, testing, List.cons_append, List.nil_append]
  refine on_list (lst univ m (nm 0) [(nm 0, nm 0)]) (by simp [ho, ht, hs, order]) (by simp [k, hm]) fun e => ?_
  refine on_seeds (by simp; rfl) (by simp [k]) (on_mask hc (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₁ a₀ b₀ d₀ s₁ _ => ?_)
  refine on_open (by simp; rfl) (by simp [k]) (on_answer (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp [k]) ?_)
  refine on_ask (j := 0) (by simp; rfl) (by simp; rfl) (by simp [k]) fun z hz => ?_
  refine on_take ⟨by simp [k], by simp, lets_take (key := key) (S := univ) (by simpa using hd) (by simp [ho])⟩ ?_
  refine on_list (lst univ m' (nm 1) [(nm 0, nm 1)]) (by simp [ho, ht, hs, order]) (by simp [k, hm, ho]) fun e => ?_
  refine on_seeds (by simp; rfl) (by simp [k]) (on_mask hc' (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₂ a₁ b₁ d₁ s₂ _ => ?_)
  refine on_open (by simp; rfl) (by simp [k]) (on_answer (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp [k]) ?_)
  refine on_ask (j := 0) (by simp; rfl) (by simp; rfl) (by simp [k]) fun z' hz' => ?_
  rw [after_nil]
  rw [s₁.shown] at hz; rw [(s₁.trans s₂).shown] at hz'
  refine ends_pure ⟨leaks hz hz' (by simp) (by simp), fun s => ?_⟩
  rw [shown_sure (s 0 (by norm_num))] at hz; rw [shown_sure (s 1 (by norm_num))] at hz'
  simp [Twice, hz, hz']
/-- Control: let salts repeat after a restart. In the same setting the signer restarts, draws its first salt again, joins the old request and takes the batch
again. Two releases then differ by `c s₁ - c' s₁`, and some end of the run has both. -/
theorem salts_needed (hk : KeyTest key.2) (hc : Steady H key m c) (hc' : Steady H key m' c') : Bounded (p := few 1 1) ∅ ∅ ∧
    Shows (some .salts) ∅ 2 H key (stock univ 0 ++ again m m' ((fun _ => .restart 0) :: taking 0 0)) (Leaks key c c') Twice := by
  refine ⟨alone, from_stock hk (by simp) fun V B h => ?_⟩
  obtain ⟨k, hd, ho, hm, ⟨ht, hs⟩, -, e₁, e₂, e₃, -, e₄⟩ := h
  simp only [again, single, listing, testing, taking, List.cons_append, List.nil_append]
  refine on_list (lst univ m (nm 0) [(nm 0, nm 0)]) (by simp [ho, ht, hs, order]) (by simp [k, hm]) fun e => ?_
  refine on_seeds (by simp; rfl) (by simp [k]) (on_mask hc (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₁ a₀ b₀ d₀ s₁ _ => ?_)
  refine on_open (by simp; rfl) (by simp [k]) (on_answer (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp [k]) ?_)
  refine on_ask (j := 0) (by simp; rfl) (by simp; rfl) (by simp [k]) fun z hz => ?_
  refine on_restart (by simp [k]) (on_draw (by simp [k]) (on_join (by simp [k, ho, order, Order.Fits]) ?_))
  refine on_take ⟨by simp [k], by simp, lets_take (key := key) (S := univ) (by simpa using hd) (by simp [ho])⟩ ?_
  refine on_list (lst univ m' (nm 1) [(nm 0, nm 1)]) (by simp [ho, ht, hs, order]) (by simp [k, hm, ho]) fun e => ?_
  refine on_seeds (by simp; rfl) (by simp [k]) (on_mask hc' (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₂ a₁ b₁ d₁ s₂ _ => ?_)
  refine on_open (by simp; rfl) (by simp [k]) (on_answer (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp [k]) ?_)
  refine on_ask (j := 0) (by simp; rfl) (by simp; rfl) (by simp [k]) fun z' hz' => ?_
  rw [after_nil]
  rw [s₁.shown] at hz; rw [(s₁.trans s₂).shown] at hz'
  refine ends_pure ⟨leaks hz hz' (by simp) (by simp), fun s => ?_⟩
  rw [shown_sure (s 0 (by norm_num))] at hz; rw [shown_sure (s 1 (by norm_num))] at hz'
  simp [Twice, hz, hz']
/-- Control: let a showing of 1 also free the attempt that was answered, so that *spent* is not final. In the same setting two releases differ by `c s₁ - c' s₁`, and
some end of the run has both. -/
theorem final_needed (hk : KeyTest key.2) (hc : Steady H key m c) (hc' : Steady H key m' c') : Bounded (p := few 1 1) ∅ ∅ ∧
    Shows (some .final) ∅ 2 H key (stock univ 0 ++ again m m' [fun _ => .show 0 (nm 0) 0 true]) (Leaks key c c') Twice := by
  refine ⟨alone, from_stock hk (by simp) fun V B h => ?_⟩
  obtain ⟨k, hd, ho, hm, ⟨ht, hs⟩, -, e₁, e₂, e₃, -, e₄⟩ := h
  simp only [again, single, listing, testing, List.cons_append, List.nil_append]
  refine on_list (lst univ m (nm 0) [(nm 0, nm 0)]) (by simp [ho, ht, hs, order]) (by simp [k, hm]) fun e => ?_
  refine on_seeds (by simp; rfl) (by simp [k]) (on_mask hc (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₁ a₀ b₀ d₀ s₁ _ => ?_)
  refine on_open (by simp; rfl) (by simp [k]) (on_answer (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp [k]) ?_)
  refine on_ask (j := 0) (by simp; rfl) (by simp; rfl) (by simp [k]) fun z hz => ?_
  rw [s₁.shown] at hz
  cases z with
  | none => exact (outs_grow _ _ _ _).mono fun o _ g => ⟨fun _ _ e => by simp [e] at g, fun s => by rw [shown_sure (s 0 (by norm_num))] at hz; cases hz⟩
  | some z =>
    refine on_show (by simp; rfl) (by simp [k]) ?_
    simp only [if_true, freed, On, ne_eq, not_true, if_false]
    refine on_list (lst univ m' (nm 1) [(nm 0, nm 1)]) (by simp [ho, ht, hs, order]) (by simp [k, hm, ho]) fun e => ?_
    refine on_seeds (by simp; rfl) (by simp [k]) (on_mask hc' (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₂ a₁ b₁ d₁ s₂ _ => ?_)
    refine on_open (by simp; rfl) (by simp [k]) (on_answer (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp [k]) ?_)
    refine on_ask (j := 0) (by simp; rfl) (by simp; rfl) (by simp [k]) fun z' hz' => ?_
    rw [after_nil]
    rw [(s₁.trans s₂).shown] at hz'
    refine ends_pure ⟨leaks hz hz' (by simp) (by simp), fun s => ?_⟩
    rw [shown_sure (s 1 (by norm_num))] at hz'
    simp [Twice, hz']

/-- The value `T(c) - T(c')` of a nonce. -/
def testShift {p : Profile} (key : Key) (V : Vault p) (a : Name) (c c' : Chal) : Fp := statistic key.2 (V.items.nonces a) c - statistic key.2 (V.items.nonces a) c'
/-- A list is masked and closed, and its attempt and kit are listed and masked again. -/
def reopened (m m' : Bytes) : Steps (few 1 1) := listing 0 (nm 0) m [(nm 0, nm 0)] ++ (fun _ => .mask 0 (nm 0) 0) :: (fun _ => .close 0 (nm 0)) ::
  (listing 0 (nm 1) m' [(nm 0, nm 0)] ++ [fun _ => .mask 0 (nm 1) 0])
/-- Control: let closing free the items of a list. In the same setting the signer lists an attempt again after its coin has shown, and one kit masks it twice. At
each end of the run the two numbers differ by `T(c) - T(c')`. -/
theorem closing_needed (hk : KeyTest key.2) (hc : Steady H key m c) (hc' : Steady H key m' c') : Bounded (p := few 1 1) ∅ ∅ ∧
    Shows (some .closing) ∅ 2 H key (stock univ 0 ++ reopened m m') (fun o V => ∃ d d', o.1.nums = [d, d'] ∧ d - d' = testShift key V (nm 0) c c') fun _ _ => True := by
  refine ⟨alone, from_stock hk (by simp) fun V B h => ?_⟩
  obtain ⟨k, hd, ho, hm, ⟨ht, hs⟩, -, e₁, e₂, e₃, -, e₄⟩ := h
  simp only [reopened, listing, List.cons_append, List.nil_append]
  refine on_list (lst univ m (nm 0) [(nm 0, nm 0)]) (by simp [ho, ht, hs, order]) (by simp [k, hm]) fun e => ?_
  refine on_seeds (by simp; rfl) (by simp [k]) (on_mask hc (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₁ a₀ b₀ d₀ s₁ h₀ => ?_)
  refine on_close (by simp [k]) (on_list (lst univ m' (nm 1) [(nm 0, nm 0)]) (by simp [ho, ht, hs, order]) (by simp [k, hm, ho]) fun e => ?_)
  refine on_seeds (by simp; rfl) (by simp [k]) (on_mask hc' (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₂ a₁ b₁ d₁ s₂ h₁ => ?_)
  rw [after_nil]
  refine ends_pure ⟨⟨d₀, d₁, by simp, ?_⟩, fun _ => trivial⟩
  simp [h₀, h₁, number, testShift, s₁.1, s₂.1]
/-- Both positions of a list are masked, and the first is asked for and shown as a pass. The second attempt and its kit are listed and masked again. -/
def remasked (m m' : Bytes) : Steps (few 1 1) := listing 0 (nm 0) m [(nm 0, nm 0), (nm 1, nm 1)] ++ (fun _ => .mask 0 (nm 0) 0) :: (fun _ => .mask 0 (nm 0) 1) ::
  (testing 0 (nm 0) 0 0 ++ (fun _ => .show 0 (nm 0) 0 true) :: (listing 0 (nm 1) m' [(nm 1, nm 1)] ++ [fun _ => .mask 0 (nm 1) 0]))
/-- Control: let a kit not be marked masked. In the same setting a showing of 1 frees a kit that has masked. Where the first position passes, the script sees two
numbers that differ by `T(c) - T(c')`, and some end of the run has this pass. -/
theorem masked_needed (hk : KeyTest key.2) (hc : Steady H key m c) (hc' : Steady H key m' c') : Bounded (p := few 1 1) ∅ ∅ ∧
    Shows (some .masked) ∅ 2 H key (stock univ 0 ++ remasked m m')
      (fun o V => ∀ z, o.1.outs = [some z] → ∃ e d d', o.1.nums = [e, d, d'] ∧ d - d' = testShift key V (nm 1) c c') fun o _ => ∃ z, o.1.outs = [some z] := by
  refine ⟨alone, from_stock hk (by simp) fun V B h => ?_⟩
  obtain ⟨k, hd, ho, hm, ⟨ht, hs⟩, -, e₁, e₂, e₃, -, e₄⟩ := h
  simp only [remasked, listing, testing, List.cons_append, List.nil_append]
  refine on_list (lst univ m (nm 0) [(nm 0, nm 0), (nm 1, nm 1)]) (by simp [ho, ht, hs, order]) (by simp [k, hm]) fun e => ?_
  refine on_seeds (by simp; rfl) (by simp [k]) (on_mask hc (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₁ a₀ b₀ d₀ s₁ h₀ => ?_)
  refine on_mask hc (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₂ a₁ b₁ d₁ s₂ h₁ => ?_
  refine on_open (by simp; rfl) (by simp [k]) (on_answer (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp [k]) ?_)
  refine on_ask (j := 0) (by simp; rfl) (by simp; rfl) (by simp [k]) fun z hz => ?_
  rw [(s₁.trans s₂).shown] at hz
  cases z with
  | none => exact (outs_grow _ _ _ _).mono fun o _ g => ⟨fun _ e => by simp [e] at g, fun s => by rw [shown_sure (s 0 (by norm_num))] at hz; cases hz⟩
  | some z =>
    refine on_show (by simp; rfl) (by simp [k]) ?_
    simp only [if_true, freed, On, ne_eq, Option.some.injEq, reduceCtorEq, not_false_eq_true]
    refine on_list (lst univ m' (nm 1) [(nm 1, nm 1)]) (by simp [ho, ht, hs, order]) (by simp [k, hm, ho]) fun e => ?_
    refine on_seeds (by simp; rfl) (by simp [k]) (on_mask hc' (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₃ a₂ b₂ d₂ s₃ h₂ => ?_)
    rw [after_nil]
    refine ends_pure ⟨fun _ _ => ⟨d₀, d₁, d₂, by simp, ?_⟩, fun _ => ⟨z, by simp⟩⟩
    simp [h₁, h₂, number, testShift, s₁.1, s₂.1, s₃.1]
/-- The second position is opened and asked to respond with no Answer. After a pass at the first position its attempt is listed, masked, opened and asked again. -/
def early (m m' : Bytes) : Steps (few 1 1) := listing 0 (nm 0) m [(nm 0, nm 0), (nm 1, nm 1)] ++ (fun _ => .mask 0 (nm 0) 0) :: (fun _ => .mask 0 (nm 0) 1) ::
  (fun _ => .open 0 (nm 0) 1 0) :: (fun _ => .respond 0 (nm 0) 1) :: (testing 0 (nm 0) 0 0 ++ (fun _ => .show 0 (nm 0) 0 true) ::
    (listing 0 (nm 1) m' [(nm 1, nm 2)] ++ [fun _ => .mask 0 (nm 1) 0, fun _ => .open 0 (nm 1) 0 0, fun _ => .respond 0 (nm 1) 0]))
/-- Control: let Respond not wait for the Answer. In the same setting, where the first position passes, the signer takes both requests to respond, on one attempt
that it masked under `c` and under `c'`. Some end of the run has this pass. On the ideal steps Respond sends nothing, and what two such messages show is a fact on values. -/
theorem respond_needed (hk : KeyTest key.2) (hc : Steady H key m c) (hc' : Steady H key m' c') : Bounded (p := few 1 1) ∅ ∅ ∧
    Shows (some .respond) ∅ 2 H key (stock univ 0 ++ early m m')
      (fun o _ => ∀ z, o.1.outs = [some z] → o.1.oks = [True, True] ∧ ∃ l l' π π', .mask l 1 π ∈ o.2.called 0 ∧ .mask l' 0 π' ∈ o.2.called 0 ∧ l.coin = nm 0 ∧
        l'.coin = nm 1 ∧ (l.at 1).attempt = (l'.at 0).attempt ∧ π.chal = c ∧ π'.chal = c') fun o _ => ∃ z, o.1.outs = [some z] := by
  refine ⟨alone, from_stock hk (by simp) fun V B h => ?_⟩
  obtain ⟨k, hd, ho, hm, ⟨ht, hs⟩, -, e₁, e₂, e₃, -, e₄⟩ := h
  simp only [early, listing, testing, List.cons_append, List.nil_append]
  refine on_list (lst univ m (nm 0) [(nm 0, nm 0), (nm 1, nm 1)]) (by simp [ho, ht, hs, order]) (by simp [k, hm]) fun e => ?_
  refine on_seeds (by simp; rfl) (by simp [k]) (on_mask hc (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₁ a₀ b₀ d₀ s₁ h₀ => ?_)
  refine on_mask hc (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₂ a₁ b₁ d₁ s₂ h₁ => ?_
  refine on_open (f := fun _ => 0) (by simp; rfl) (by simp [k]) (on_respond (by simp; rfl) (by simp [k]) ?_)
  refine on_open (by simp; rfl) (by simp [k]) (on_answer (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp [k]) ?_)
  refine on_ask (j := 0) (by simp; rfl) (by simp; rfl) (by simp [k]) fun z hz => ?_
  rw [(s₁.trans s₂).shown] at hz
  cases z with
  | none => exact (outs_grow _ _ _ _).mono fun o _ g => ⟨fun _ e => by simp [e] at g, fun s => by rw [shown_sure (s 0 (by norm_num))] at hz; cases hz⟩
  | some z =>
    refine on_show (by simp; rfl) (by simp [k]) ?_
    simp only [if_true, freed, On, ne_eq, Option.some.injEq, reduceCtorEq, not_false_eq_true]
    refine on_list (lst univ m' (nm 1) [(nm 1, nm 2)]) (by simp [ho, ht, hs, order]) (by simp [k, hm, ho]) fun e => ?_
    refine on_seeds (by simp; rfl) (by simp [k]) (on_mask hc' (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₃ a₂ b₂ d₂ s₃ h₂ => ?_)
    refine on_open (f := fun _ => 0) (by simp; rfl) (by simp [k]) (on_respond (by simp; rfl) (by simp [k]) ?_)
    rw [after_nil]
    exact ends_pure ⟨fun _ _ => ⟨by simp, lst univ m (nm 0) [(nm 0, nm 0), (nm 1, nm 1)], lst univ m' (nm 1) [(nm 1, nm 2)], ⟨a₁, b₁, c⟩, ⟨a₂, b₂, c'⟩, by simp⟩,
      fun _ => ⟨z, by simp⟩⟩

end OutsideTables.Controls
