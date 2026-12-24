import Cost.Witness.Flurry
import Cost.Proof.Flurry.Queries
import Cost.Proof.Flurry.Mems
import Flurry.Witness.Full
/-! # An honest run of Flurry within the caps -/
noncomputable section
set_option maxRecDepth 8000
set_option synthInstance.maxSize 8000
namespace Cost.Flurry.Witness
open Classical Common _root_.Flurry _root_.Flurry.Setup _root_.Flurry.Wit.Full Val Finset
open _root_.Nilas (stock)
open Data (code)

/-- A KEM that draws one byte, sends it as the ciphertext, and puts it first in the key. It serves to run the game with several parties, and hides nothing. -/
def drawn : Kit := ⟨quote (code (([], []) : Bytes × Bytes)),
  .comp (.pair (ap .add .id (.num 256)) (ap .add .id (.num (2 ^ 256)))) (.comp (.draw 1) (.pair (.num 0) (.num 8))), ap .add (ap .low .snd (.num 8)) (.num (2 ^ 256))⟩
/-- It meets both premises of the claim at each price, and it never fails. -/
def DrawnMet : Prop := (∀ g, drawn.Within g (2 ^ 16)) ∧ (∀ L, Bounded (stock L) drawn.kem (2 * L + 4)) ∧ Setup.failure drawn.kem = 0
/-- At 128 parties an Open, a Reveal and an Answer fit `2^19` bits, with numbers of 64 bits, names, salts and terms of 64 bytes and a message of 47,000 bytes. -/
def Admits : Prop := ∀ F : Form, F.Ok → ∀ κ < 2 ^ 64, ∀ τ < 2 ^ 64, let fits (x : Call F.G) := Brief (F := F) (2 ^ 19) (.core x)
  (∀ e sum, e.grp.length ≤ 64 → e.salt.length ≤ 64 → e.terms.length ≤ 64 → fits (.open κ e sum)) ∧
  (∀ salt S L sum msg, salt.length ≤ 64 → msg.length ≤ 47000 → fits (.reveal κ τ salt S L sum msg)) ∧ ∀ sd, fits (.answer τ sd)
variable {F : Form}
/-- A ciphertext or a signature that is too long is replaced. -/
def trim (s : Sig) : Sig := if (code s).size ≤ 2 ^ 16 then s else Nilas.Witness.blank
def clip (c : Bytes × Sig) : Bytes × Sig := (if Small c.1 then c.1 else [], trim c.2)
/-- The honest coordinator of `Flurry.Wit.Full`, which here names the KEM keys `ek` for the corrupt parties and passes on strings through `clip` and `trim`. -/
def filtered {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} (e : Roles G) (ek : K.EK) (blank : K.CT × I.Sig)
    (clip : K.CT × I.Sig → K.CT × I.Sig) (trim : I.Sig → I.Sig) : Adversary G I K 1 := fun i =>
  (·.getD ⟨⟨⟨∅, 0, [], []⟩, ⟨0, 0, 0⟩, [], 0, Nat.zero_le _, Fin.elim0⟩, ∅, fun _ => blank.2⟩) <$> OptionT.run do
    let c ← move (.list [] i.2.1 fun _ => ek)
    let _ ← among e.D () fun j => move (.join j fun l => clip (((c l j).bind fun y => y.2.map (y.1, ·)).getD blank))
    let k ← makeKey e i.1
    let v ← among e.D blank.2 fun j => do got ((← move (.vouch (Wit.Full.place e.D j))).map trim)
    let _ ← handOver e k
    let sg ← session e i.1.2 k
    pure ⟨⟨k.r, .of i.1 k.t, e.msg, 1, le_rfl, fun _ => sg⟩, e.D, v⟩
def careful (e : Roles F.G) : Rival F 1 := filtered (I := stock F.L) (K := F.kit.kem) e ([] : Bytes) (([], Nilas.Witness.blank) : Bytes × Sig) clip trim
/-- **The caps admit an honest run.** Take any form in range with this KEM and one pass or more, and roles that meet `Roles.Ok` with a message of up to 47,000
bytes (`Flurry.Wit.Full.Meets` gives two of three beside a corrupt party, and 86 of 128). The coordinator meets the caps with moves of `2^19` bits, and the rules with
`2 N + 7` queries. With a positive chance the makers open, finish and vouch for a key, the certificate passes, all signers bind and answer one request,
and the signature passes. No rate is claimed. The run is no forgery, so it does not show that a lattice term is needed. -/
def Reached : Prop := (∀ F : Form, F.Ok → F.kit = drawn → 0 < F.L → ∀ e : Roles F.G, e.Ok → e.msg.length ≤ 47000 →
    Capped (careful e) ⟨F.N ^ 2 + 12 * F.N + 1, 3 * F.N, F.N, 1, 2 ^ 19, 2 ^ 24⟩ ∧ (Rules.counted (2 * F.N + 7)).Bounds Move.isHash (careful e) ∧
    ∃ c, 0 < chanceOf (game (strings F.G F.kit) (careful e) (Signed e c))) ∧
  ∀ large, ∀ L < 2 ^ 16, Form.Ok ⟨large, 3, 2, 2, L, {2}, drawn⟩ ∧ Fill large 3 2 2 {2} {0, 1} {0, 1} {0}

/-! ## The KEM -/
def keyOf (x : Fin 256) : PairKey := Fin.cons x 0
theorem code_one (x : Fin 256) : code ([x] : Bytes) = num (x + 256) := congrArg num (by simp [Nat.ofDigits])
theorem code_keyOf (x : Fin 256) : code (keyOf x) = num (x + 2 ^ 256) := by
  have z : Nat.ofDigits 256 ((List.ofFn (0 : Fin 31 → Fin 256)).map Fin.val ++ [1]) = 2 ^ 248 := by decide +kernel
  refine congrArg num ?_
  rw [keyOf, List.ofFn_succ, List.map_cons, List.cons_append, Nat.ofDigits_cons]
  simp only [Fin.cons_zero, Fin.cons_succ]
  exact congrArg (x.val + ·) ((congrArg (256 * ·) z).trans (by norm_num))
abbrev bytes : PMF Val := (unif (Fin (2 ^ 8))).map fun x => num x.val
theorem run_enc (g v) : ∃ n : Val → ℕ, (∀ x : Fin 256, n (num x) ≤ 1000) ∧
    run (alone g).library drawn.enc v = .draw bytes fun w => .ret (pair (num (w.nat + 256)) (num (w.nat + 2 ^ 256)), n w) := by
  refine ⟨_, fun x => ?_, rfl⟩
  have : x.val.size ≤ 8 := Nat.size_le.2 x.isLt
  have a : Nat.size 256 ≤ 9 := Nat.size_le.2 (by decide)
  have b : (2 ^ 256).size ≤ 257 := Nat.size_le.2 (by decide)
  have c : Nat.size 8 ≤ 4 := Nat.size_le.2 (by decide)
  have f : (alone g).library.fee 1 (pair (num 0) (num 8)) = 8 := rfl
  dsimp only [Val.nat, Val.fst, Val.snd]
  rw [Nat.size_zero, f]; omega
theorem run_dec (g) (d c : Bytes) : ∃ n ≤ (code c).size + 800, run (alone g).library drawn.dec (code (d, c)) = .ret (code (keyOf ⟨(code c).nat % 256, Nat.mod_lt _ (by decide)⟩), n) := by
  rw [code_keyOf]
  refine ⟨1 + 5 + 1 + ((code c).nat.size + Nat.size 8 + 1) + 1 + 258 + 1 + (((code c).nat % 2 ^ 8).size + (2 ^ 256).size + 1) + 1, ?_, rfl⟩
  have : ((code c).nat % 2 ^ 8).size ≤ 8 := Nat.size_le.2 (Nat.mod_lt _ (by decide))
  have e : (code c).size = (code c).nat.size + 1 := rfl
  have a : Nat.size 8 ≤ 4 := Nat.size_le.2 (by decide)
  have b : (2 ^ 256).size ≤ 257 := Nat.size_le.2 (by decide)
  omega
theorem drawn_gen : drawn.kem.keygen = pure ([], []) := played_quote ..
theorem drawn_enc (e) : drawn.kem.encaps e = .draw bytes fun w => .ret (decode (pair (num (w.nat + 256)) (num (w.nat + 2 ^ 256)))) := rfl
theorem enc_at (x : Fin 256) : (decode (pair (num (x + 256)) (num (x + 2 ^ 256))) : Bytes × PairKey) = ([x], keyOf x) := by
  rw [← code_one, ← code_keyOf]; exact decode_code (([x], keyOf x) : Bytes × PairKey)
theorem drawn_dec (d c : Bytes) : drawn.kem.decaps d c = pure (keyOf ⟨(code c).nat % 256, Nat.mod_lt _ (by decide)⟩) := by
  obtain ⟨n, -, e⟩ := run_dec 0 d c
  change played drawn.dec (code (d, c)) = _
  rw [played, Ladder.Oracles.result, e]; exact congrArg Prog.ret (decode_code _)
theorem dec_one (d : Bytes) (x : Fin 256) : drawn.kem.decaps d [x] = pure (keyOf x) := by
  rw [drawn_dec]; exact congrArg (fun y => pure (keyOf y)) (Fin.ext (by simp [code_one, Val.nat, Nat.mod_eq_of_lt x.isLt]))
theorem mem_bytes {w : Val} : w ∈ bytes.support ↔ ∃ x : Fin 256, num x = w := by
  rw [PMF.mem_support_map_iff]; exact ⟨fun ⟨x, _, e⟩ => ⟨x, e⟩, fun ⟨x, e⟩ => ⟨x, PMF.mem_support_uniformOfFintype _, e⟩⟩
theorem small_one (x : Fin 256) : Small [x] := (bytes_size _).trans_le (by simp)
theorem drawnMet : DrawnMet := by
  refine ⟨fun g => ⟨(kitMet.1 g).1.imp id fun h => Ends.mono (fun _ _ u => ⟨u.1.trans (by decide), u.2⟩) h, fun e _ => ?_, fun d c _ hc => ?_⟩,
    fun L => ⟨(kitMet.2.1 L).1, (kitMet.2.1 L).2.1, (kitMet.2.1 L).2.2.1, by rw [drawn_gen]; trivial, fun _ _ => trivial, fun _ _ => by rw [drawn_dec]; exact ⟨trivial, trivial⟩⟩, ?_⟩
  · obtain ⟨n, l, e⟩ := run_enc g (code e)
    refine ⟨by rw [link, e]; exact fun _ _ => trivial, ?_⟩
    rw [Pays, e]
    intro w hw
    obtain ⟨x, rfl⟩ := mem_bytes.1 hw
    exact ⟨(l x).trans (by decide), ([x], keyOf x), by rw [← show pair _ _ = code (([x], keyOf x) : Bytes × PairKey) from congrArg₂ pair (code_one x).symm (code_keyOf x).symm]; rfl,
      small_one x⟩
  · obtain ⟨n, l, e⟩ := run_dec g d c
    refine ⟨by rw [link, e]; trivial, ?_⟩
    rw [Pays, e]
    exact ⟨by have : (code c).size ≤ 2 ^ 15 := hc; change n + 0 ≤ _; omega, _, rfl⟩
  · rw [Setup.failure, drawn_gen, LawfulMonad.pure_bind, drawn_enc]
    refine (congrArg ENNReal.toReal ((PMF.apply_eq_zero_iff _ _).2 fun h => ?_)).trans ENNReal.toReal_zero
    obtain ⟨w, hw, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    obtain ⟨x, rfl⟩ := mem_bytes.1 hw
    change True ∈ (law (drawn.kem.decaps [] (decode (pair (num (x + 256)) (num (x + 2 ^ 256))) : Bytes × PairKey).1 >>= fun y =>
      pure (y ≠ (decode (pair (num (x + 256)) (num (x + 2 ^ 256))) : Bytes × PairKey).2)) _).support at h
    rw [enc_at, dec_one] at h
    simpa using (PMF.mem_support_pure_iff _ _).1 h

/-! ## Sizes -/
theorem tagged {α : Type} [Data α] (t : ℕ) (x : α) {b : ℕ} (h : (code x).size + 7 ≤ b) (ht : t < 32 := by decide) : (code (t, x)).size ≤ b :=
  (size_tagged t x ht).2.trans h
theorem admits : Admits := fun F ok κ hκ τ hτ => by
  have : Fine F := ⟨ok⟩
  have a := Nilas.size_nat hκ; have b := Nilas.size_nat hτ
  refine ⟨fun e sum h₁ h₂ h₃ => tagged 5 _ ?_, fun salt S L sum msg h₁ h₂ => tagged 11 _ ?_, fun sd => tagged 12 _ ?_⟩
  · have := bytes_le h₁; have := bytes_le h₂; have := bytes_le h₃; have := size_set e.D; have := size_digs e.ds; have := cover_size sum
    have : (code e).size = (code (e.grp, e.D, e.ds, e.salt, e.terms)).size := rfl
    simp only [size_two] at *; omega
  · have := bytes_le h₁; have := bytes_le h₂; have := size_set S; have := size_digs L; have := cover_size sum
    simp only [size_two]; omega
  · have := size_row (f := sd) fun i => seed_size _
    simp only [size_two]; omega

/-! ## The caps -/
section
variable {α β : Type}
abbrev Planned (F : Form) := Plan F.G (stock F.L) F.kit.kem
def bad (y : Step F) : Bool := !y.isHash && ¬ (Brief (2 ^ 19) y ∧ Neat y)
/-- No move is bad or fixes the list, and each result meets Q. -/
def Along (Q : α → Prop) : Prog (Step F) Move.Reply (Option α) → Prop
  | .ret o => ∀ a ∈ o, Q a | .draw _ k => ∀ b, Along Q (k b) | .ask x k => (bad x = false ∧ isList x = false) ∧ ∀ r, Along Q (k r)
theorem Along.out {Q : α → Prop} {P : β → Prop} {f : Option α → β} (h0 : P (f none)) (h1 : ∀ a, Q a → P (f (some a))) :
    ∀ {p : Prog (Step F) Move.Reply (Option α)}, Along Q p → Law.Calls isList (f <$> p) 0 ∧ Law.Calls bad (f <$> p) 0 ∧ Leaves P (f <$> p)
  | .ret none, _ => ⟨trivial, trivial, h0⟩ | .ret (some a), h => ⟨trivial, trivial, h1 a (h a rfl)⟩
  | .draw _ _, h => ⟨fun b _ => ((h b).out h0 h1).1, fun b _ => ((h b).out h0 h1).2.1, fun b => ((h b).out h0 h1).2.2⟩
  | .ask x _, h => ⟨⟨(congrArg Bool.toNat h.1.2).le, fun r => by rw [Nat.zero_sub]; exact ((h.2 r).out h0 h1).1⟩,
    ⟨(congrArg Bool.toNat h.1.1).le, fun r => by rw [Nat.zero_sub]; exact ((h.2 r).out h0 h1).2.1⟩, fun r => ((h.2 r).out h0 h1).2.2⟩
theorem a_bind {Q : α → Prop} {Q' : β → Prop} {p : Planned F α} {f : α → Planned F β} (hp : Along Q p.run) (hf : ∀ a, Q a → Along Q' (f a).run) :
    Along Q' (p >>= f).run := by
  rw [OptionT.run_bind, Option.elimM]
  generalize p.run = m at hp
  induction m with
  | ret o => cases o; exacts [nofun, hf _ (hp _ rfl)]
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem a_pure {Q : α → Prop} {a : α} (h : Q a) : Along (F := F) Q (pure a : Planned F α).run := fun _ e => Option.some.inj e ▸ h
theorem a_each {Q : α → Prop} {n : ℕ} {f : Fin n → Planned F α} (h : ∀ j, Along Q (f j).run) : Along (fun v => ∀ j, Q (v j)) (each n f).run := by
  induction n with
  | zero => exact a_pure fun j => j.elim0
  | succ n ih => exact a_bind (h 0) fun _ a => a_bind (ih fun j => h j.succ) fun _ b => a_pure fun j => by cases j using Fin.cases; exacts [a, b _]
theorem a_among {Q : α → Prop} {D : Finset (Party F.G)} {x : α} {f : Party F.G → Planned F α} (hx : Q x) (h : ∀ j ∈ D, Along Q (f j).run) :
    Along (fun v => ∀ j, Q (v j)) (among D x f).run := a_each fun j => by split; exacts [h j (by assumption), a_pure hx]
theorem not_bad {x : Step F} (h : Brief (2 ^ 19) x ∧ Neat x) : bad x = false := by rw [bad, decide_eq_false (not_not.2 h), Bool.and_false]
theorem a_move {x : Step F} (h : Brief (2 ^ 19) x ∧ Neat x) (l : isList x = false := by rfl) : Along (fun _ => True) (move x).run := ⟨⟨not_bad h, l⟩, fun _ _ _ => trivial⟩
theorem a_ask {x : Call F.G} (h : Brief (F := F) (2 ^ 19) (.core x) ∧ Neat (F := F) (.core x)) : Along (F := F) (fun _ => True) (ask x : Planned F _).run := a_move h
theorem a_g (x : GIn F.G) : Along (F := F) (fun _ => True) (ask (.g x) : Planned F _).run := ⟨⟨rfl, rfl⟩, fun _ _ _ => trivial⟩
theorem a_h (y : Bytes) : Along (F := F) (fun _ => True) (ask (.h y) : Planned F _).run := ⟨⟨rfl, rfl⟩, fun _ _ _ => trivial⟩
theorem a_got {Q : α → Prop} {o : Option α} (h : ∀ a ∈ o, Q a) : Along (F := F) Q (got o : Planned F α).run := h
theorem a_first {x : Step F} {f : x.Value → Planned F α} {Q : α → Prop} {P : β → Prop} {d : Option α → β} (hx : bad x = false) (h : ∀ c, Along Q (f c).run)
    (h0 : P (d none)) (h1 : ∀ a, Q a → P (d (some a))) :
    Law.Calls isList (d <$> (move x >>= f).run) 1 ∧ Law.Calls bad (d <$> (move x >>= f).run) 0 ∧ Leaves P (d <$> (move x >>= f).run) := by
  have z (n : ℕ) : ∀ {p : Prog (Step F) Move.Reply β}, Law.Calls isList p 0 → Law.Calls isList p n := fun {p} => by
    induction p generalizing n with
    | ret => exact fun _ => trivial
    | draw l k ih => exact fun u b hb => ih b n (u b hb)
    | ask y k ih => exact fun u => ⟨u.1.trans (Nat.zero_le _), fun r => ih r _ (Nat.zero_sub _ ▸ u.2 r)⟩
  refine ⟨⟨Bool.toNat_le _, fun r => z _ ?_⟩, ⟨(congrArg Bool.toNat hx).le, fun r => ?_⟩, fun r => ?_⟩ <;> cases r
  exacts [trivial, ((h _).out h0 h1).1, trivial, by rw [Nat.zero_sub]; exact ((h _).out h0 h1).2.1, h0, ((h _).out h0 h1).2.2]
theorem a_all {D : Finset (Party F.G)} {x : α} {f : Party F.G → Planned F α} (h : ∀ j ∈ D, Along (fun _ => True) (f j).run) :
    Along (fun _ => ∀ _ : Party F.G, True) (among D x f).run := a_among trivial h
end
attribute [local irreducible] Along
variable [hF : Fine F] {e : Roles F.G}
theorem card_small (D : Finset (Party F.G)) : #D ≤ 128 := (card_le_univ _).trans ((Fintype.card_fin _).trans_le hF.out.2.2.1)
theorem place_small (D : Finset (Party F.G)) (j) : Wit.Full.place D j ≤ 128 := card_small _
theorem num_size {n : ℕ} (h : n ≤ 3 * 128) : (code n).size ≤ 65 := Nilas.size_nat (k := 64) (by omega)
/-- The string to vouch for is short. -/
def Plainly (k : Wit.Full.Made F.G) : Prop := k.r.pk.length = 1952 ∧ k.r.terms = []
theorem size_vouch {k : Wit.Full.Made F.G} (h : Plainly k) : (code k.r).size ≤ 17000 := by
  have := size_set k.r.D; have := Nilas.dig_size k.r.kid; have := bytes_le h.1.le; have := bytes_le (k := 0) (h.2 ▸ le_rfl : k.r.terms.length ≤ 0)
  have : (code k.r).size = (code (k.r.D, k.r.kid, k.r.pk, k.r.terms)).size := rfl
  simp only [size_two] at *; omega
theorem a_key (a) : Along Plainly (makeKey e a : Planned F _).run := by
  have n (j) := num_size ((place_small e.D j).trans (by decide))
  have z : (code ([] : Bytes)).size = 2 := bytes_size _
  unfold makeKey
  refine a_bind (a_all fun j _ => a_ask (x := .offer [] j) ⟨tagged 4 _ (by have := size_party j; simp only [size_two]; omega), trivial⟩) fun o _ => a_bind (a_g _) fun kid _ => a_bind (a_g _) fun w _ => ?_
  refine a_bind (a_all fun j _ => a_ask ⟨(admits F hF.out _ ((place_small e.D j).trans_lt (by decide)) 0 (by decide)).1 _ _ (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _), trivial⟩)
    fun sp _ => a_bind (a_among (Q := fun _ => ∀ _ : Party F.G, True) (fun _ => trivial) fun i _ => a_all fun j _ =>
      a_ask (x := .agree (Wit.Full.place e.D i) j) ⟨tagged 6 _ (by have := size_party j; have := n i; simp only [size_two]; omega), trivial⟩) fun tag _ => ?_
  refine a_bind (a_all fun i _ => a_ask (x := .finish _ _ _) ⟨tagged 7 _ ?_, trivial⟩) fun v _ => a_bind (a_all fun i _ => a_ask (x := .check _ _) ⟨tagged 8 _ ?_, trivial⟩) fun _ _ =>
    a_bind (a_all fun j _ => a_g (.commit (.piece [] j) (sp j))) fun _ _ => a_pure ⟨PK.length_encode _, rfl⟩
  · have := n i; have := size_row (f := sp) fun i => seed_size _
    exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (n i) (Nat.add_le_add_right (Nat.add_le_add this (share_size _)) 1)) 1) 7).trans (by decide)
  · have := n i; have := size_row (f := fun j => tag j i) fun j => tag_size _
    rw [size_two]; omega
theorem cost_small : e.cost < 2 ^ 64 := by
  have : e.cost ≤ 640 * 2 ^ 32 + (#e.S - F.G.T + 1) ^ 2 - 1 := (Nat.le_mul_of_pos_right _ (by positivity)).trans (charge_mul _ _)
  have := Nat.pow_le_pow_left (show #e.S - F.G.T + 1 ≤ 129 by have := card_small e.S; omega) 2
  omega
theorem a_handOver {k : Wit.Full.Made F.G} (h : Plainly k) : Along (fun _ => ∀ _ : Party F.G, True) (handOver e k : Planned F _).run := by
  have z : (code ([] : Bytes)).size = 2 := bytes_size _
  have c := Nilas.size_nat (cost_small (e := e))
  refine a_all fun i _ => a_bind (a_ask ⟨tagged 13 _ ?_, trivial⟩) fun nu _ => a_bind (a_ask ⟨tagged 14 _ ?_, cost_small⟩) fun tag _ =>
    a_bind (a_ask ⟨tagged 15 _ ?_, fun _ => cost_small⟩) fun _ _ => a_pure trivial
  · have := size_party i; have := size_vouch h; have := size_digs k.ds; have := share_size (k.dealt i); have := tag_size (k.v i)
    simp only [size_two]; omega
  · have := size_party i; have := num_size ((place_small e.D i).trans (by decide)); have := Nilas.dig_size nu
    simp only [size_two]; omega
  · have := num_size (show #e.D + Wit.Full.place e.R i ≤ _ by have := card_small e.D; have := place_small e.R i; omega); have := size_set {i}
    have := size_row (f := fun _ : Party F.G => e.cost) fun _ => c; have := size_row (f := fun _ : Party F.G => tag) fun _ => tag_size _
    simp only [size_two]; omega
theorem a_session (hm : e.msg.length ≤ 47000) (A) (k : Wit.Full.Made F.G) : Along (fun s : Sig => s.ct.length ≤ 48) (session e A k : Planned F _).run := by
  have κ (i) : e.key i ≤ 3 * 128 := by have := card_small e.D; have := place_small e.R i; have := place_small e.D i; unfold Roles.key; split <;> omega
  have τ (i) : e.token i ≤ 3 * 128 := by have := card_small e.D; have := card_small e.R; have := place_small e.S i; unfold Roles.token; omega
  have ad (i) := admits F hF.out _ ((κ i).trans_lt (by decide)) _ ((τ i).trans_lt (by decide))
  unfold session muOf challengeOf
  refine a_bind (a_all fun i _ => a_ask (x := .commit (e.key i)) ⟨tagged 10 _ (by have := num_size (κ i); omega), trivial⟩) fun o _ => ?_
  refine a_bind (a_bind (a_h _) fun _ _ => a_bind (a_h _) fun _ _ => a_pure (Q := fun _ => True) trivial) fun _ _ => a_bind (a_g _) fun _ _ => ?_
  refine a_bind (a_all fun i _ => a_ask ⟨(ad i).2.1 _ _ _ _ _ (Nat.zero_le _) hm, trivial⟩) fun sd _ => ?_
  refine a_bind (a_all fun i _ => a_bind (a_ask ⟨(ad i).2.2 _, trivial⟩) fun _ _ => a_got fun _ _ => trivial) fun _ _ => a_bind (a_all fun i _ => a_g (.commit (.token k.r.kid i) (sd i))) fun _ _ => ?_
  exact a_bind (a_bind (a_h _) fun _ _ => a_bind (a_h _) fun _ _ => a_pure (Q := fun x : Bytes × _ => x.1.length ≤ 48) (List.length_take_le ..)) fun _ h => a_pure h
omit hF in
theorem trim_size (s : Sig) : (code (trim s)).size ≤ 2 ^ 16 := by
  unfold trim; split_ifs with h; exacts [h, (Nilas.Witness.size_sig (Nat.zero_le _)).trans (by decide)]
omit hF in
theorem join_fine (j) (c : Party F.G → Bytes × Sig) : Brief (2 ^ 19) (.join j fun l => clip (c l) : Step F) ∧ Neat (.join j fun l => clip (c l) : Step F) :=
  ⟨fun l => (trim_size (c l).2).trans (by decide), fun l => by change Small (ite _ _ _); split_ifs with h; exacts [h, small_nil]⟩
theorem size_out (o : Output F.G (stock F.L) 1) (h₁ : (code o.f.r).size ≤ 17000) (h₂ : o.f.msg.length ≤ 47000) (h₃ : ∀ i, (o.f.sig i).ct.length ≤ 48)
    (h₄ : ∀ j, (code (α := Sig) (o.vouches j)).size ≤ 2 ^ 16) : (code o).size ≤ 2 ^ 24 := by
  have a : (code o.f.pk.rho).size ≤ 258 := tag_size _
  have b := Ladder.size_mat o.f.pk.A
  have c : (code o.f.pk.t1).size ≤ 20000 := (Cost.Small.out o.f.pk.t1).trans (by decide +kernel)
  have d := bytes_le h₂; have f := size_set o.V; have g := size_row (f := (o.vouches : _ → Sig)) h₄
  have i : (code (List.ofFn o.f.sig)).size ≤ o.f.m * (40000 + 1) + 1 := Nilas.size_fn fun i => Nilas.Witness.size_sig (h₃ i)
  have := o.f.few
  have : (code o).size = (code (o.f.r, (o.f.pk.rho, o.f.pk.A, o.f.pk.t1), o.f.msg, List.ofFn o.f.sig, o.V, (o.vouches : _ → Sig))).size := rfl
  simp only [size_two] at *; omega
theorem kept_to (hm : e.msg.length ≤ 47000) (i) : Law.Calls isList (careful e i) 1 ∧ Law.Calls bad (careful e i) 0 ∧ Leaves (fun f => (code f).size ≤ 2 ^ 24) (careful e i) := by
  have blank : (code Nilas.Witness.blank).size ≤ 2 ^ 16 := (Nilas.Witness.size_sig (Nat.zero_le _)).trans (by decide)
  have none : (code (⟨∅, 0, [], []⟩ : Vouch F.G)).size ≤ 17000 := by
    have := size_set (F := F) ∅; have := Nilas.dig_size 0; have : (code ([] : Bytes)).size = 2 := bytes_size _
    change (code ((∅ : Finset (Party F.G)), (0 : Dig), ([] : Bytes), ([] : Bytes))).size ≤ _
    simp only [size_two]; omega
  unfold careful filtered
  refine a_first (Q := fun f : Output F.G (stock F.L) 1 => (code f).size ≤ 2 ^ 24) (not_bad ⟨trivial, Nat.zero_le _, fun _ => small_nil⟩) (fun c => ?_)
    (size_out _ none (Nat.zero_le _) (fun i => i.elim0) fun _ => blank) fun _ h => h
  refine a_bind (a_all fun j _ => a_move (join_fine j _)) fun _ _ => ?_
  refine a_bind (a_key _) fun k hk => a_bind (a_among (Q := fun s : Sig => (code s).size ≤ 2 ^ 16) blank fun j _ =>
    a_bind (a_move ⟨tagged 18 _ (by have := num_size ((place_small e.D j).trans (by decide)); omega), trivial⟩) fun o _ => a_got fun s hs => ?_) fun v hv => ?_
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hs; exact trim_size _
  exact a_bind (a_handOver hk) fun _ _ => a_bind (a_session hm _ k) fun sg h => a_pure (size_out _ (size_vouch hk) hm (fun _ => h) hv)
omit hF in
theorem calls_careful {c : Step F → Bool} {h s d v : ℕ} (W : ∀ x, (c x).toNat ≤ wt h s d v x) (i) : (careful e i).Calls c
    (h * (2 * F.N + 7) + s * (F.N ^ 2 + 12 * F.N + 1) + d * (3 * F.N) + v * F.N) := by
  refine Prog.Calls.map (Prog.Calls.mono (a := s + (F.G.N * s + (_ + (F.G.N * (s + 0) + (_ + (_ + 0)))))) (c_bind (c_move W _ _) fun _ =>
    c_bind (c_among _ fun _ => c_move W _ _) fun _ => c_bind (c_key W e _) fun _ =>
    c_bind (c_among _ fun _ => c_bind (c_move W _ _) fun _ => c_got _) fun _ => c_bind (c_handOver W e _) fun _ =>
    c_bind (c_session W e _ _) fun _ => c_pure _) ?_)
  change _ ≤ h * (2 * F.G.N + 7) + s * (F.G.N ^ 2 + 12 * F.G.N + 1) + d * (3 * F.G.N) + v * F.G.N
  ring_nf; rfl
omit hF in
theorem counted : Moves (careful e) (F.N ^ 2 + 12 * F.N + 1) (3 * F.N) F.N ∧ ∀ i, Law.Calls Move.isHash (careful e i) (2 * F.N + 7) := by
  refine ⟨fun i => ⟨(calls_careful (h := 0) (s := 1) (d := 0) (v := 0) (fun x => ?_) i).mono (by simp),
    (calls_careful (h := 0) (s := 0) (d := 1) (v := 0) (fun x => ?_) i).mono (by simp),
    (calls_careful (h := 0) (s := 0) (d := 0) (v := 1) (fun x => ?_) i).mono (by simp)⟩,
    fun i => ((calls_careful (h := 1) (s := 0) (d := 0) (v := 0) (fun x => ?_) i).mono (by simp)).law⟩ <;>
  rcases x with x | _ | _ | _ | _ <;> first | exact le_rfl | (cases x <;> exact le_rfl)

/-! ## One path of the run -/
section
open _root_.Flurry.Wit (fv)
omit hF
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {g : (z : Bytes ⊕ GIn G) → _root_.Flurry.Low G z} {Λ : Lasting G I K (fv g)}
  {S : Strings G K} {own : Party G → PairKey} {e : Roles G} {u : Draws G} {eS : ℝ} {ek blank clip trim}
theorem played_out (fit : G.Fit eS) (ok : e.Ok) (pos : Possible e u) (words : Words e u g) (peak : G.Peak (challenge e (fv g) u))
    (hk : (fun _ => ek) = fun i => (Λ.kem i).1) (hc : ∀ i j m, clip ((Λ.link i j).1, Λ.sig i m) = ((Λ.link i j).1, Λ.sig i m)) (hs : ∀ i m, trim (Λ.sig i m) = Λ.sig i m) :
    Can g (fun r => Ended Λ S e u r.1.1 r.1.2 r.2.1)
      (((filtered e ek blank clip trim (u.a, fun i => (Λ.id i).1, fun i => (Λ.kem i).1)).serve
        (fun x => (host S False (fun i => (Λ.kem i).1) own x).run) ⟨none, fun i => (Λ.id i).1, fun _ _ => none, ∅, [], []⟩).serve
        (Wit.keyedBelow (fun i => (Λ.id i).2) (fun i => (Λ.kem i).2) u.a) (.empty, ⟨Mem.named, 0, 0, 0⟩)) := by
  rw [filtered, serve_map, serve_map, can_map, hk]
  refine Can.mono (P := fun r => ∃ x, r.1.1 = some x ∧ Ended Λ S e u x r.1.2 r.2.1) ?_ (by rintro ⟨⟨_, _⟩, _⟩ ⟨x, rfl, h⟩; exact h)
  let J := Λ.top u.a S own
  show J.W _ (_, _) fun x t => Ended Λ S e u x t.1 t.2.1
  refine J.bind (list_run fun out d ho hd => J.bind (J.among' (fun _ => ()) (fun E t => Desked Λ S E t.1 ∧
    t.2.2 = ⟨Mem.named, 0, 0, 0⟩ ∧ ∃ nm, t.2.1 = { Mem.empty with named := nm } ∧ ∀ j ∈ E, nm j = Λ.row own j) ?_
    ⟨hd, rfl, 0, rfl, nofun⟩ ?_))
  · rintro E - j hj hn - ⟨d, _, _⟩ ⟨hd, rfl, nm, rfl, f⟩
    refine join_run hd hn (ok.2.2.2.2.1 j hj) (fun i l => by
      rw [ho i j (ok.2.2.2.2.1 j hj i l.le) l]; exact hc ..) fun d hd => ⟨rfl, hd, rfl, _, rfl, fun i hi => ?_⟩
    by_cases c : i = j
    · subst c; exact Function.update_self ..
    · exact (Function.update_of_ne c ..).trans (f i ((mem_insert.1 hi).resolve_left c))
  rintro - ⟨d, _, _⟩ - - ⟨hd, rfl, nm, rfl, f⟩
  have sym : ∀ i ∈ e.D, ∀ j ∈ e.D, nm i j = nm j i := fun i hi j hj => by rw [f i hi, f j hj, Lasting.row_comm]
  let C (d : Desk G I K) (hd : Desked Λ S e.D d) : Core I K g u.a e.D :=
    core g (fun i => (Λ.id i).2) (fun i => (Λ.kem i).2) u.a S (fun i => (Λ.kem i).1) own d hd.1 hd.2.2.2.1
  have down {α : Type} {p : Plan G I K α} {d s} {P : α → Desk G I K × Wit.St G → Prop} (hd : Desked Λ S e.D d)
      (h : (C d hd).W p s fun x t => P x (d, t)) : J.W p (d, s) P :=
    J.mono (P := fun x t => t.1 = d ∧ P x (d, t.2)) h (by rintro _ ⟨_, _⟩ ⟨rfl, h⟩; exact h)
  refine J.bind (down hd (key_run _ ok pos words.1.symm sym fun k t kept keyed => ?_))
  refine J.bind (J.among' (fun j => Λ.sig j (S.vouch [] k.r)) (fun E t => Desked Λ S e.D t.1 ∧ Keyed e u nm _ k t.2 ∧
    ∀ i ∈ E, (i, S.vouch [] k.r) ∈ t.1.signed ∧ (i, k.r) ∈ t.2.1.vouched) ?_ ⟨hd, keyed, nofun⟩ ?_)
  · rintro E - j hj - - ⟨d, m, s⟩ ⟨hd, keyed, f⟩
    obtain ⟨⟨c, hc, made, i, checked, ⟨v, done⟩, vouch, -⟩, -⟩ := keyed.2.2 j hj
    refine J.bind (vouch_run hd hc done ⟨made, checked⟩ (J.pure ⟨(hs _ _).trans (by rw [vouch, i]), hd.sign _, keyed, fun x hx => ?_⟩))
    dsimp only [Mem.afterVouch]; rw [vouch, i]
    rcases mem_insert.1 hx with rfl | hx
    exacts [⟨.head _, .head _⟩, ⟨.tail _ (f x hx).1, .tail _ (f x hx).2⟩]
  rintro v ⟨d, s⟩ hv' - ⟨hd, keyed, f⟩
  refine J.bind (down hd (handOver_run _ ok (kept.2.1 ▸ words.1.symm) kept keyed fun _ t ready e1 => ?_))
  refine J.bind (down hd (session_run _ fit ok pos words.2 sym kept peak ready fun t ct e2 e3 l => J.pure ⟨hd, k.r, ct, ?_, rfl,
    kept.1.1, kept.1.2.2.1 ▸ kept.1.2.2.2, fun j hj => ⟨hv' j hj, (f j hj).1, ?_⟩, e3, l⟩))
  · rw [kept.1.2.2.1]
  · rw [e2, e1]; exact (f j hj).2
theorem can_sign (fit : G.Fit eS) (ok : e.Ok) (pos : Possible e u) (words : Words e u g) (pass : Wit.Full.Passes e (fv g) u)
    (hk : (fun _ => ek) = fun i => (Λ.kem i).1) (hc : ∀ i j m, clip ((Λ.link i j).1, Λ.sig i m) = ((Λ.link i j).1, Λ.sig i m)) (hs : ∀ i m, trim (Λ.sig i m) = Λ.sig i m) :
    Can g (fun a => a) (game S (filtered e ek blank clip trim) (Signed e (challenge e (fv g) u))) := by
  refine (can_bind _ _).2 (can_left (can_each (fun i => (Λ.idGen i).can) ((can_bind _ _).2 (can_left (can_each
    (fun i => (Λ.kemGen i).can) ⟨0, PMF.mem_support_uniformOfFintype _, u.a, PMF.mem_support_uniformOfFintype _, ?_⟩)))))
  refine (can_bind (Prog.serve _ (front S False _ _ _ _ u.a) _) _).2 ?_
  rw [front, Wit.serve_bind', can_bind]
  refine (played_out (Λ := Λ) fit ok pos words pass.1 hk hc hs).mono ?_
  rintro ⟨⟨⟨f, V, vs⟩, d⟩, m, s⟩ ⟨hd, r, ct, rfl, rfl, hD, hpk, hv', hS, l⟩
  dsimp only at hd hv' l ⊢
  rw [Wit.serve_bind', can_bind]
  have hT : G.T ≤ #e.S := ok.1
  refine Can.mono (certified_run (P := fun _ t => Desked Λ S e.D t.1 ∧ t.2 = (m, s)) hd
    ⟨hD.ge, hT.trans (card_le_card ok.2.1)⟩ (fun j hj => ⟨(hv' j hj).1, (hv' j hj).2.1⟩) fun d hd => ⟨hd, rfl⟩) ?_
  rintro ⟨⟨_, d'⟩, _⟩ ⟨x, rfl, hd', rfl⟩
  refine (can_bind _ _).2 (can_reading _ _ ?_)
  have honest (i) (hi : i ∈ e.S) : i ∉ G.C := ok.2.2.2.2.1 i (ok.2.1 hi) i le_rfl
  obtain ⟨i, hi⟩ : e.S.Nonempty := card_pos.1 ((Nat.zero_le _).trans_lt (fit.few.1.trans_le hT))
  exact ⟨rfl, hd'.2.2.2.2, fun j hj => (hv' j hj).2.2, ⟨fun _ => passes_ok pass, fun i j _ => Subsingleton.elim i j, hpk, fun _ => rfl⟩,
    rfl, fun _ => pass.2.2.2, rfl, pass.1, ct, ⟨hS ▸ hT, ⟨i, mem_sdiff.2 ⟨hS ▸ hi, honest i hi⟩⟩,
      fun i hi => (l i (hS ▸ (mem_sdiff.1 hi).1)).1⟩, hS, fun i hi => (l i hi).2⟩
end
omit hF in
theorem leaf_of_can {Z α : Type} {V : Z → Type} {g : (z : Z) → V z} {P Q : α → Prop} : ∀ {p : Prog Z V α}, Leaves P p → Can g Q p → ∃ a, P a ∧ Q a
  | .ret a, h, c => ⟨a, h, c⟩ | .draw _ _, h, ⟨b, _, c⟩ => leaf_of_can (h b) c | .ask _ _, h, c => leaf_of_can (h _) c
section
omit hF
variable {large : Bool} {N T U L : ℕ} {C : Finset (Fin N)}
theorem keys_work (hN : N ≤ 128) (H : Bytes → Out) : ∃ Λ : Wit.Full.Lasting (Rows.setting large N T U C) (stock (L + 1)) drawn.kem H,
    ((fun _ => ([] : Bytes)) = fun i => (Λ.kem i).1) ∧ (∀ a b, Small (Λ.link a b).1) ∧ ∀ a m, trim (Λ.sig a m) = Λ.sig a m := by
  obtain ⟨Λ₀, drawn₀⟩ := (draw large N T U C hN).2.2.1 false (L + 1)
  have l : N ≤ 256 := by omega
  have work : Wit.Full.Keys.Work (⟨Λ₀.id, fun _ => ([], []), fun i _ => ([Fin.castLE l i], keyOf (Fin.castLE l i))⟩ :
      Wit.Full.Keys (Rows.setting large N T U C) (stock (L + 1)) drawn.kem) H :=
    ⟨(drawn₀.work _).1, fun j => ⟨drawn_gen ▸ may_of_can rfl, fun _ _ h => Fin.castLE_injective l (List.singleton_injective h), fun i =>
      ⟨drawn_enc _ ▸ may_of_can ⟨_, mem_bytes.2 ⟨Fin.castLE l i, rfl⟩, enc_at _⟩, (dec_one [] (Fin.castLE l i)).symm ▸ may_of_can rfl⟩⟩⟩
  obtain ⟨Λ, e₀⟩ := work.lasting
  refine ⟨Λ, by rw [show Λ.kem = _ from congrArg Wit.Full.Keys.kem e₀], fun a b => by rw [show Λ.link = _ from congrArg Wit.Full.Keys.link e₀]; exact small_one _, fun a m => ?_⟩
  obtain ⟨_, h, rfl⟩ := leaf_of_can (Gyre.sign_short _ (L + 1) (Λ.id a).2.1 (Λ.id a).2.2 m) (Λ.sign a m).can
  exact if_pos (le_trans (by change _ ≤ _ + (code (α := Sig) (Λ.sig a m)).size + 1; omega) h)
theorem draws_pass (hN : N ≤ 128) {e : Roles (Rows.setting large N T U C)} (hb : 11 ≤ (Rows.row large #e.D).b) (g : Wit.Full.Tables (Rows.setting large N T U C))
    (calm : ∀ y, (Rows.setting large N T U C).Peak (sampleInBall (g.H y))) {i} (hi : i ∈ e.S) : ∃ u, Possible e u ∧ Words e u g ∧ Wit.Full.Passes e g.H u := by
  let u := Wit.Full.lone e g 0 0 i
  obtain ⟨piece, small, -⟩ := draw large N T U C hN
  obtain ⟨hR, hw⟩ := radii _ (Rows.entry_mem #e.D)
  have zero (n k) : size (0 : Vec n ℤ) ≤ k := size_zero.trans_le (Nat.zero_le _)
  refine ⟨u, ⟨fun j _ => piece _ (zero ..) (zero ..), fun j _ => ?_⟩, ⟨rfl, rfl⟩, (lone_passes (u := u) hi rfl hb hR (small e u fun j => ⟨zero .., zero ..⟩) (calm _)).1⟩
  by_cases c : j = i
  · subst c
    obtain ⟨ws, e1⟩ : ∃ ws, (Rows.entry #e.D).y1 = 1 :: ws := List.head?_eq_some_iff.1 hw
    rw [show u.y j = _ from Pi.single_eq_same ..]
    refine pair_mem (fun k => ?_) fun _ => zero_mem _
    rw [e1]
    refine small_mem _ ((natAbs_le_size _ k).trans ((size_rot _ _).trans_le (size_le_iff.2 fun l => ?_)))
    by_cases h : l = 0 <;> simp [h]
  · rw [show u.y j = 0 from Pi.single_eq_of_ne c _]
    exact pair_mem (fun _ => zero_mem _) fun _ => zero_mem _
theorem positive (hC : #C < T) (hT : T ≤ N) (hN : N ≤ 128) (e : Roles (Rows.setting large N T U C)) (re : e.Ok) (S) :
    ∃ c, 0 < chanceOf (game S (filtered (I := stock (L + 1)) (K := drawn.kem) e ([] : Bytes) (([], Nilas.Witness.blank) : Bytes × Sig) clip trim) (Signed e c)) := by
  have fit := Rows.fit large N T U C hC hT (hN.trans_lt (by decide))
  obtain ⟨o, -, calm⟩ := calm_exists
  obtain ⟨g, hg⟩ : ∃ g : Wit.Full.Tables (Rows.setting large N T U C), ∀ y, g.H y = o := ⟨fun | .inl _ => o | .inr x => x.law.support_nonempty.some, fun _ => rfl⟩
  obtain ⟨i, hi⟩ : e.S.Nonempty := card_pos.1 ((Nat.zero_le _).trans_lt (fit.few.1.trans_le re.1))
  obtain ⟨u, pos, words, pass⟩ := draws_pass hN (fit.row _).1 g (fun y => by rw [hg y]; exact calm) hi
  obtain ⟨Λ, h₁, h₂, h₃⟩ := keys_work (large := large) (T := T) (U := U) (C := C) (L := L) hN (Wit.fv g)
  have hc (a b m) : clip ((Λ.link a b).1, Λ.sig a m) = ((Λ.link a b).1, Λ.sig a m) := congrArg₂ Prod.mk (if_pos (h₂ a b)) (h₃ a m)
  have := can_sign (I := stock (L + 1)) (K := drawn.kem) (g := g) (Λ := Λ) (S := S) (ek := ([] : Bytes)) (blank := (([], Nilas.Witness.blank) : Bytes × Sig))
    (clip := clip) (trim := trim) fit re pos words pass h₁ hc h₃
  exact ⟨_, (Wit.Full.both this).2⟩
end
omit hF in
theorem reached : Reached := by
  refine ⟨fun F ok hk hL e re hm => ?_, fun large L hL => ⟨⟨(by decide : #({2} : Finset (Fin 3)) < 2), (by decide : 2 ≤ 3), (by decide : 3 ≤ 128), (by decide : 2 ≤ 2 ^ 64), hL⟩, (meets.1 large).2⟩⟩
  have : Fine F := ⟨ok⟩
  have hN : F.N ≤ 128 := ok.2.2.1
  refine ⟨⟨⟨by change F.N ^ 2 + 12 * F.N + 1 ≤ _; have := Nat.pow_le_pow_left hN 2; omega, hN.trans (by decide), (by decide : 2 ^ 16 ≤ 2 ^ 19)⟩, counted.1, kept_to hm⟩,
    (Common.Hop.rulesMeet _ _ _ _ _).1 _ _ counted.2, ?_⟩
  obtain ⟨large, N, T, U, L, C, kit⟩ := F
  obtain rfl : kit = drawn := hk
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_of_gt hL)
  exact positive ok.1 ok.2.1 hN e re _
end Cost.Flurry.Witness
