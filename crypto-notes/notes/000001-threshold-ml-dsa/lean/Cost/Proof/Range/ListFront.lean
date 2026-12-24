import Cost.Proof.Range.ListTools
import Cost.Proof.StepPick
/-! # The front of the game with digests, over any hashes, signer and steps -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
namespace Cost.Range.Lists
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open RangeKeys.Sampler (Blocks dealing)
open RangeKeys.Hashed (Book Name Start Members Front Cut Bits)
open RangeKeys.Lists (Turn Listing bareDealing blank)
open Cost.Nilas (size_fn size_nat code_pair code_some code_of_sized sized_of_code ev_join dig_size ex_if ex_then ex_opt)
open Cost.Nilas.Core (code_fst code_snd code_maybe)
open Cost.Short (ev_fst ev_up ev_both ev_at ev_sf)
variable {G : Setting} {B : Book G} {X : Full.Dealing G} {Q τ α : Type} {R : Q → Type}

abbrev Stepped (B : Book G) := (L : Hashed.Inner B) → Full.State L.on
abbrev Seat (B : Book G) (τ : Type) := Front B × Stepped B × τ
/-- The queries, the hashes of names, the signer and the steps of a session, with a further state. -/
structure Kit (B : Book G) (X : Full.Dealing G) (Q : Type) (R : Q → Type) (τ : Type) where
  (ask : (x : Hashed.Move B X) → Prog Q R x.Reply) (nm : Name B → Prog Q R Dig) (sg : Fin B.n → Bytes → Prog Q R (Option G.Γ.Sig))
  turn : (κ : Fin G.U) → (S : Finset (Party G)) → (t : Hashed.Steps B X κ S) → Full.State (B.inner κ S).on → τ →
    Prog Q R (((t.move κ).Reply × Full.State (B.inner κ S).on) × τ)
def vouching (K : Kit B X Q R τ) (κ : Fin G.U) (i : Party G) (pk : PK) (u : Seat B τ) : Option (Start B × Fin B.n) → Prog Q R (Option G.Γ.Sig × Seat B τ)
  | some (x, j) => if (i, pk.encode ++ B.code (B.inner κ x.1.bad)) ∈ (u.2.1 (B.inner κ x.1.bad)).1.vouched then (fun y => (y.1, y.2, u.2)) <$>
      Hashed.signs (fun y => K.nm (.list y)) K.sg u.1 j (.inl x.1) pk x.2.1 (some (κ, i)) else pure (none, u)
  | none => pure (none, u)
def front (K : Kit B X Q R τ) : (x : Hashed.Move B X) → Seat B τ → Prog Q R (x.Reply × Seat B τ)
  | .open x, u => do
    let κ := B.index (← K.nm (.session (← K.nm (.list (.inl x.1)), x.2)))
    pure ((), u.1.begin κ x, u.2)
  | .turn κ S t, u => if (u.1.opened κ).map (·.1.bad) = some S then
      (fun y => (some y.1.1, u.1, update u.2.1 (B.inner κ S) y.1.2, y.2)) <$> K.turn κ S t (u.2.1 (B.inner κ S)) u.2.2 else pure (none, u)
  | .vouch κ i pk, u => vouching K κ i pk u ((u.1.opened κ).bind fun x => (x.1.1 i).map (x, ·))
  | .other j x pk terms, u => if Hashed.Foreign x then (fun y => (y.1, y.2, u.2)) <$> Hashed.signs (fun y => K.nm (.list y)) K.sg u.1 j x pk terms none else pure (none, u)
  | .sign j m, u => if Hashed.Free B m then (·, u) <$> K.sg j m else pure (none, u)
  | x, u => (·, u) <$> K.ask x
/-- The sizes and the plain encodings. -/
class Plainly (B : Book G) (pre : outParam Bytes) : Prop where
  (N : G.N ≤ 128) (n : B.n ≤ 2 ^ 20) (most : B.most ≤ 2 ^ 64) (short : pre.length ≤ 90) (names : ∀ κ : Fin G.U, κ.val < 2 ^ 512)
  (index : ∀ d, code d = num ((B.index d).val + 2 ^ 512)) (str : ∀ d pk terms, B.str d pk terms = Hashed.Plain.vouch pre d pk terms)
  (code : ∀ κ S, B.code (B.inner κ S) = record S (B.index.symm κ)) (free : ∀ m, Hashed.Free B m ↔ ¬ (pre <+: m ∧ pre.length + 64 + 1952 ≤ m.length))
theorem inner_inj {κ κ' : Fin G.U} {S S' : Finset (Party G)} (e : B.inner κ S = B.inner κ' S') : (κ, S) = (κ', S') := by
  have a : B.index.symm κ = B.index.symm κ' := List.ofFn_injective (congrArg (·.2.1) e)
  refine Prod.ext (B.index.symm.injective a) (Finset.ext fun i => ?_)
  have : (if i ∈ S then none else some i) = (if i ∈ S' then none else some i) := congrFun (congrArg (·.1) e) i
  by_cases u : i ∈ S <;> by_cases u' : i ∈ S' <;> simp_all
theorem inner_bad (κ : Fin G.U) (S : Finset (Party G)) (i : Party G) : i ∈ (B.inner κ S).bad ↔ i ∈ S := by simp [Listing.bad, Book.mark]
theorem inner_sound {L : Members B} (h : L.Sound) (κ : Fin G.U) : (B.inner κ L.bad).Sound :=
  ⟨(congrArg card (Finset.ext (inner_bad κ _))).trans_le h.1, fun i j x a b => by
    simp only [Book.mark] at a b; split_ifs at a b; exact (Option.some.inj a).trans (Option.some.inj b).symm⟩
def opens (u : Front B) : ℕ := #{k | u.opened k ≠ none}
theorem opens_begin {u : Front B} {κ x} (h : u.opened κ = none) : opens { u with opened := update u.opened κ (some x) } = opens u + 1 := by
  rw [opens, opens, ← card_insert_of_notMem (a := κ) (by simp [h])]
  exact congrArg card (Finset.ext fun k => by by_cases e : k = κ <;> simp [e, update_apply])
def fronted (W : ℕ) : Rep (Front B) := fun u w => table asCode u.opened w.fst ∧ (∀ κ, ∀ x ∈ u.opened κ, (code x).size ≤ W ∧ x.1.Sound) ∧ w.snd = num (opens u) ∧ opens u ≤ B.most
def stepped (W : ℕ) : Rep (Stepped B) := fun s w => ∀ κ S, fullState W (s (B.inner κ S)) (w.get (code (κ, S)).path)
/-- The world, a fixed value, the opened sessions with their number, the states of the steps, and the further state. -/
def seat (W : ℕ) (wa fix : Val) (T : Rep τ) : Rep (Seat B τ) := fun u w => w.fst = pair wa fix ∧ fronted W u.1 w.snd.fst ∧ stepped W u.2.1 w.snd.snd.fst ∧ T u.2.2 w.snd.snd.snd
theorem seat_blank {W wa fix} {T : Rep τ} {e v} (h : T e v) : seat W wa fix T ((⟨fun _ => none, []⟩, fun _ => (.empty, ∅), e) : Seat B τ) (pair (pair wa fix) (pair (num 0) (pair (num 0) v))) :=
  ⟨rfl, ⟨fun _ => get_zero _, nofun, congrArg num (by simp [opens]), by simp [opens]⟩, fun _ _ => by
    rw [show (pair (pair wa fix) (pair (num 0) (pair (num 0) v))).snd.snd.fst = num 0 from rfl, get_zero]; exact ⟨state_empty W, asSet_zero (by simp)⟩, h⟩
theorem size_list (x : Members B ⊕ Bytes) : (code (.list x : Name B)).size = (code x).size + 3 := by
  change Nat.size 1 + 1 + (code x).size + 1 = _; rw [Nat.size_one]; omega
variable [Data X.Bits] [Data G.Γ.Sig]
/-- The codes for the parts of a kit. -/
structure Tools (J : Port Q R) (K : Kit B X Q R τ) (wa fix : Val) (T : Rep τ) (W b fn fs : ℕ) (ft : Hashed.Move B X → ℕ) (cn cs ct : Code) : Prop where
  name : ∀ x, (code x).size ≤ W + 2 ^ 10 → Ex lib 0 J (code x) (K.nm x) asCode cn fn
  sign : ∀ j m, (code m).size ≤ W + 17000 → Ex lib 0 J (pair (code (j, m)) fix) (K.sg j m) (sized b) cs fs
  turn : ∀ κ S t s w e v u, Seeds.Neat (t.move κ) → (code t).size ≤ W → (B.inner κ S).Sound → asSet S u → fullState W s w → T e v →
    Ex lib 0 J (pair (code (κ, S, t)) (pair (pair wa (pair u (code (some (B.code (B.inner κ S)))))) (pair w v))) (K.turn κ S t s e)
      (fun y z => both (sized b) (fullState W) y.1 z.fst ∧ T y.2 z.snd) ct (ft (.turn κ S t))
variable {pre : Bytes} [h : Plainly B pre] {E : Library} {v : Val} {c : Code} {m : ℕ}
include h
theorem few : G.f ≤ 42 := by have := h.N; unfold Setting.f; omega
theorem size_name (κ : Fin G.U) : (code κ).size ≤ 513 := size_nat (h.names κ)
theorem size_set (S : Finset (Party G)) : (code S).size ≤ 400 := (size_fn (b := 2) fun _ => Small.out _).trans (by have := h.N; omega)
theorem ev_index {d : Dig} (e : Ev E v d asCode c m) : Ev E v (B.index d) (sized 513) (ap .low c (.num 512)) (m + 600) := by
  have a : Ev E v ((B.index d).val + 2 ^ 512) (sized 514) c m := e.as fun _ u => ⟨u.trans (h.index d), (show _ = code d from u) ▸ dig_size d⟩
  exact ((a.low (Cost.ev_num 512 11 (by decide +kernel))).as fun _ u => by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (h.names _)] at u; exact ⟨u.1, u.1 ▸ size_nat (h.names _)⟩).le (by omega)
theorem ev_digest {κ : Fin G.U} (e : Ev E v κ asCode c m) : Ev E v (B.index.symm κ) asCode (ap .add c (ap .shl (.num 1) (.num 512))) (m + 1700) := by
  have a : Ev E v κ.val (sized 513) c m := e.as fun _ u => ⟨u, (show _ = code κ from u) ▸ size_nat (h.names κ)⟩
  have b := (Cost.ev_num (E := E) (v := v) 1 2).shl (Cost.ev_num 512 11 (by decide +kernel)) le_rfl
  exact ((inferInstance : Ev E v (κ.val + 1 * 2 ^ 512) _ _ _).as fun _ u => u.1.trans (by rw [h.index, Equiv.apply_symm_apply, one_mul]; rfl)).le (by omega)
variable (B) in
/-- On (the table of corrupt places, the code of a name): the code of the record. -/
theorem coded_made : Made 600 fun c => ∀ E κ (S : Finset (Party G)) u, asSet S u → Ev E (pair u (code κ)) (B.code (B.inner κ S)) (sized 2100) c 5810000 :=
  ⟨_, fun E κ S u p => (((ev_fst (r := fun _ z => z = u) (x := ()) rfl).two (ev_digest (B := B) (ev_snd rfl))).comp (c' := (record_made G.N h.N).code) (m' := 5800000)
    fun _ ⟨_, _, e, a, b⟩ => by subst e a b; exact h.code κ S ▸ (record_made G.N h.N).spec E S _ _ p).le (by omega), Sized.out.trans (by decide +kernel)⟩
variable (B) in
theorem sound_code : Made 600 fun c => ∀ E (L : Members B), Ev E (code L) L.Sound (sized 2) c 4000010 :=
  ⟨_, fun E L => (evAfter (c' := .fst) (k := 1) ((sound_made G.N G.f h.N (few (B := B))).spec E B.n h.n L.1) rfl).le (by omega), Sized.out.trans (by decide +kernel)⟩
variable (B) in
theorem bad_code : Made 300 fun c => ∀ E (L : Members B), Ev E (code L) L.bad asSet c 24010 :=
  ⟨_, fun E L => (evAfter (c' := .fst) (k := 1) ((bad_made G.N h.N).spec E B.n L.1) rfl).le (by omega), Sized.out.trans (by decide +kernel)⟩
abbrev ending (W b : ℕ) (wa fix : Val) (T : Rep τ) {β : Type} [Data β] : Rep (β × Seat B τ) := both (sized (b + 3)) (seat W wa fix T)
omit h in
theorem deny [Data α] {W b wa fix} {T : Rep τ} {u : Seat B τ} (e : Ev E v u (seat W wa fix T) c m) : Ev E v ((none : Option α), u) (ending W b wa fix T) (.pair (.num 0) c) (m + 2) :=
  (ev_both (rd (x := (none : Option α)) (r := sized (b + 3)) (.num 0) 1 ⟨rfl, Nat.le_add_left 1 (b + 2)⟩) e).le (by omega)
variable (B X) (cn cs ct : Code) {kn ks kt : ℕ} [Sized cn kn] [Sized cs ks] [Sized ct kt]
/-- The claim for a move, on (its fields, the state). -/
abbrev Fronts (c : Code) (x : Hashed.Move B X) (t : Val) : Prop := ∀ (Q τ : Type) (R : Q → Type) (J : Port Q R) (K : Kit B X Q R τ) wa fix (T : Rep τ) W b fn fs ft u w,
  Tools J K wa fix T W b fn fs ft cn cs ct → t.size ≤ W → seat W wa fix T u w →
  Ex lib 0 J (pair t w) (front K x u) (ending W b wa fix T) c (2 * fn + fs + ft x + 2 ^ 24 + 2 ^ 22 + 2 ^ 6 * W)
theorem open_made : Made (2 * kn + 1000) fun c => ∀ x : Start B, Fronts B X cn cs ct c (.open x) (code x) := by
  have : Sized (.num B.most) 66 := sized_num' (h.most.trans_lt (by decide))
  apply Exists.intro
  refine ⟨fun x Q τ R J K wa fix T W b fn fs ft u w H l hs => ?_, ?_⟩
  · have sz : (code x).size = (code x.1).size + (code x.2).size + 1 := rfl
    have fin (d e : Held (asCode : Rep Dig)) : Ev lib (pair (pair (pair (code x) w) d.w) e.w) ((), u.1.begin (B.index e.a) x, u.2) (ending W b wa fix T) _ 4010000 :=
     ((ev_index (B := B) (ev_snd e.ok)).keep fun t p => by
      let κ := B.index e.a
      obtain ⟨rfl, -⟩ := p
      let y := pair (pair (pair (pair (code x) w) d.w) e.w) (code κ)
      have k : Ev lib y κ (sized 513) _ _ := ev_snd ⟨rfl, size_name (B := B) κ⟩
      have tb : Ev lib y u.1.opened (table asCode) _ _ := rd (.comp .fst (.comp .fst (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))))) 13 hs.2.1.1
      have ct : Ev lib y (opens u.1) (sized 66) _ _ := rd (.comp .snd (.comp .fst (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))))) 13
        ⟨hs.2.1.2.2.1, hs.2.1.2.2.1 ▸ size_nat (k := 65) (by have := hs.2.1.2.2.2; have := h.most; omega)⟩
      have test := (ev_and (ev_none (ev_get tb k)) (ev_and (evAfter (c' := .comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))) (k := 9) ((sound_code B).spec lib x.1) rfl)
        (ev_not (ev_le (ev_num B.most 65 (h.most.trans_lt (by decide))) ct)))).test (p' := u.1.opened κ = none ∧ x.1.Sound ∧ #{k | u.1.opened k ≠ none} < B.most)
          (and_congr_right fun _ => and_congr_right fun _ => not_le)
      have one : Ev lib y (opens u.1 + 1) (sized _) _ _ := have := ev_num (E := lib) (v := y) 1 1 (by decide); inferInstance
      have fr : Ev lib y (u.1.begin κ x) (fronted W) _ _ := Ev.branch test (fun _ => test_zero)
        (fun p => ((Nilas.Core.ev_put tb k (rd (E := lib) (v := y) (x := some x) (r := asCode) (.pair (.num 1) (.comp .fst (.comp .fst (.comp .fst .fst)))) 10 rfl)).two one).as fun _ ⟨_, _, e, a, b⟩ => by
          rw [Front.begin, if_pos p, e]
          refine ⟨a, fun k z hz => ?_, (opens_begin p.1).symm ▸ b.1, (opens_begin p.1).trans_le p.2.2⟩
          by_cases o : k = κ
          · subst o; obtain rfl : x = z := by simpa using hz
            exact ⟨l, p.2.1⟩
          · exact hs.2.1.2.1 k z (by simpa [update_of_ne o] using hz))
        fun p => rd (.comp .fst (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst))))) 11 (by rw [Front.begin, if_neg p]; exact hs.2.1)
      exact ((rd (E := lib) (v := y) (x := ()) (r := fun _ z => z = pair (num 0) w) (.pair (.num 0) (.comp .snd (.comp .fst (.comp .fst .fst)))) 9 rfl).two fr).comp
        (c' := .pair (.num 0) (.pair (.comp .fst (.comp .snd .fst)) (.pair .snd (.comp .snd (.comp .snd (.comp .snd .fst)))))) (m' := 17) (r' := ending W b wa fix T)
        fun _ ⟨_, z, e, a, b⟩ => by subst e a; exact ⟨_, _, rfl, ⟨⟨rfl, Nat.le_add_left 1 _⟩, hs.1, b, hs.2.2⟩, le_rfl⟩).le (by norm_num [wd_eq, size_log])
    exact (ex_then ((H.name (.list (.inl x.1)) (by rw [size_list]; change 1 + (code x.1).size + 1 + 3 ≤ _; omega)).after (v := pair (code x) w)
      (c' := .pair (.num 1) (.pair (.num 0) (.comp .fst .fst))) (k := 8) rfl) fun d => ex_then ((H.name (.session (d.a, x.2)) (by
        have := dig_size d.a; change 1 + ((code d.a).size + (code x.2).size + 1) + 1 ≤ _; omega)).after (v := pair (pair (code x) w) d.w) (c' := .pair (.num 0) (.pair .snd (.comp .snd (.comp .fst .fst)))) (k := 9)
          (by rw [show d.w = _ from d.ok]; rfl)) fun e => Nilas.ex_pure (x := ((), u.1.begin (B.index e.a) x, u.2)) ((fin d e).as fun _ => id)).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by norm_num [size_log]; omega)
/-- On (the code of (the list, the key, the terms), the code of an identity, the fixed value). -/
theorem signs_made : Made (kn + ks + 7000) fun c => ∀ (Q τ : Type) (R : Q → Type) (J : Port Q R) (K : Kit B X Q R τ) wa fix (T : Rep τ) W b fn fs ft u j x pk terms o,
    Tools J K wa fix T W b fn fs ft cn cs ct → (code x).size ≤ W + 2 → (code terms).size ≤ W → Ex lib 0 J (pair (code (x, pk, terms)) (pair (code j) fix))
      (Hashed.signs (fun y => K.nm (.list y)) K.sg u j x pk terms o) (fun y z => sized b y.1 z ∧ y.2.opened = u.opened) c (fn + fs + 6700000 + 2 * W) := by
  apply Exists.intro
  refine ⟨fun Q τ R J K wa fix T W b fn fs ft u j x pk terms o H l l' => ?_, ?_⟩
  · have fin (d : Held (asCode : Rep Dig)) : Ex lib 0 J (pair (pair (code (x, pk, terms)) (pair (code j) fix)) d.w)
        ((·, { u with signed := ⟨j, x, d.a, pk, terms, o⟩ :: u.signed }) <$> K.sg j (B.str d.a pk terms)) (fun y z => sized b y.1 z ∧ y.2.opened = u.opened) _ (fs + 6600100 + 2 * W) := id <| by
      have s := evAfter (E := lib) (v := pair (pair (code (x, pk, terms)) (pair (code j) fix)) d.w) (c' := .pair .snd (.comp .snd (.comp .fst .fst))) (k := 7)
        ((vouch_made pre h.short).spec lib W d.a pk terms l') (by rw [show d.w = _ from d.ok]; rfl)
      rw [← h.str] at s
      exact ⟨((Ex.from (p := K.sg j (B.str d.a pk terms)) (r' := sized b) (c' := cs) (n' := fs) (((rd (x := j) (r := asCode) (.comp .fst (.comp .snd .fst)) 5 rfl).two s).two (rd (x := ()) (r := fun _ z => z = fix) (.comp .snd (.comp .snd .fst)) 5 rfl))
        fun _ ⟨_, _, e, ⟨_, _, e', a, b⟩, c⟩ => by
          subst e e' a c; obtain ⟨rfl, b⟩ := b
          exact H.sign j _ b).out.left _ fun _ _ _ ⟨p, p'⟩ => ⟨⟨p, rfl⟩, by omega⟩)⟩
    exact (ex_then ((H.name (.list x) (by rw [size_list]; omega)).after (c' := .pair (.num 1) (.comp .fst .fst)) (k := 6) rfl) fin).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by norm_num [size_log]; omega)
omit h in
theorem ending_of {W b wa fix} {T : Rep τ} {u : Seat B τ} {w z : Val} {y : Option G.Γ.Sig × Front B} (hs : seat W wa fix T u w) (p : sized b y.1 z ∧ y.2.opened = u.1.opened) :
    ending W b wa fix T (y.1, y.2, u.2) (pair z w) :=
  ⟨sized_le (Nat.le_add_right ..) p.1, hs.1, ⟨p.2 ▸ hs.2.1.1, p.2 ▸ hs.2.1.2.1, by rw [opens, p.2]; exact hs.2.1.2.2.1, by rw [opens, p.2]; exact hs.2.1.2.2.2⟩, hs.2.2⟩
theorem other_made : Made (kn + ks + 8000) fun c => ∀ j x pk terms, Fronts B X cn cs ct c (.other j x pk terms) (code (j, x, pk, terms)) := by
  apply Exists.intro
  refine ⟨fun j x pk terms Q τ R J K wa fix T W b fn fs ft u w H l hs => ?_, ?_⟩
  · have sz : (code (j, x, pk, terms)).size = (code j).size + ((code x).size + ((code pk).size + (code terms).size + 1) + 1) + 1 := rfl
    let y := pair (code (j, x, pk, terms)) w
    have test : Ev lib y (Hashed.Foreign x) (sized 2) (.ite (.comp .fst (.comp .fst (.comp .snd .fst))) (.num 1)
        (.ite (.comp (sound_code B).code (.comp .snd (.comp .fst (.comp .snd .fst)))) (.num 0) (.num 1))) 4000100 := by
      rcases x with L | z
      · have a := ev_not (evAfter (v := y) (c' := .comp .snd (.comp .fst (.comp .snd .fst))) (k := 7) ((sound_code B).spec lib L) rfl)
        exact (Ev.branch (p := False) (t := ()) (rt := fun _ z => z = num 0) (m' := 0) (rd _ 7 rfl) (fun _ e => by simp [e]) False.elim fun _ =>
          a.test ⟨fun n L' e => Sum.inl.inj e ▸ n, fun n => n L rfl⟩).le (by omega)
      · exact (Ev.branch (p := True) (t := ()) (rt := fun _ z => z = num 1) (m'' := 0) (rd _ 7 rfl) (fun _ e => by simp [e]) (fun _ => ev_true nofun) fun n => (n trivial).elim).le (by decide)
    have all {d : Decidable (Hashed.Foreign x)} := @ex_if _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d _ _ test (fun _ => Ex.mapBy (f := fun y => (y.1, y.2, u.2)) (r' := ending W b wa fix T)
      (((signs_made B X cn cs ct).spec Q τ R J K wa fix T W b fn fs ft u.1 j x pk terms none H (by omega) (by omega)).after
        (c' := .pair (.comp .snd .fst) (.pair (.comp .fst .fst) (.comp .snd (.comp .fst .snd)))) (k := 13) (by rw [← show w.fst.snd = fix by rw [hs.1]; rfl]; rfl))
        fun z => rd (.pair .snd (.comp .snd .fst)) 5 (ending_of B hs z.ok)) fun _ => Nilas.ex_pure (deny (α := G.Γ.Sig) (ev_snd hs))
    exact Ex.mono all (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by norm_num [size_log]; omega)
theorem sign_made : Made (ks + 2000) fun c => ∀ j m, Fronts B X cn cs ct c (.sign j m) (code (j, m)) := by
  apply Exists.intro
  refine ⟨fun j m Q τ R J K wa fix T W b fn fs ft u w H l hs => ?_, ?_⟩
  · have sz : (code (j, m)).size = (code j).size + (code m).size + 1 := rfl
    have test := ((rd (E := lib) (v := pair (code (j, m)) w) (r := sized W) (x := m) (.comp .snd .fst) 3 ⟨rfl, by omega⟩).comp ((free_made pre h.short).spec lib W m)).test (h.free m).symm
    have all {d : Decidable (Hashed.Free B m)} := @ex_if _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d _ _ test (fun _ => Ex.mapBy (f := (·, u)) (r' := ending W b wa fix T)
      ((H.sign j m (by omega)).after (c' := .pair .fst (.comp .snd (.comp .fst .snd))) (k := 7) (by rw [← show w.fst.snd = fix by rw [hs.1]; rfl]; rfl))
        fun z => rd (w := pair z.w w) (.pair .snd (.comp .snd .fst)) 5 ⟨sized_le (Nat.le_add_right ..) z.ok, hs⟩) fun _ => Nilas.ex_pure (deny (α := G.Γ.Sig) (ev_snd hs))
    exact Ex.mono all (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by norm_num [size_log]; omega)
omit h [Data X.Bits] [Data G.Γ.Sig] in
theorem stepped_put {W} {s : Stepped B} {w z : Val} {κ S} {y : Full.State (B.inner κ S).on} (p : stepped W s w) (p' : fullState W y z) :
    stepped W (update s (B.inner κ S) y) (w.put (code (κ, S)).path z) := fun κ' S' => by
  rw [get_put]
  by_cases e : (κ', S') = (κ, S)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rw [if_pos rfl, update_self]; exact p'
  · rw [if_neg fun u => e (code_inj u), update_of_ne fun u => e (inner_inj u)]; exact p κ' S'
theorem size_two (κ : Fin G.U) (S : Finset (Party G)) : (code (κ, S)).size ≤ 914 := by
  have := size_name (B := B) κ; have := size_set (B := B) S; change (code κ).size + (code S).size + 1 ≤ _; omega
theorem turn_made : Made (kt + 2000) fun c => ∀ κ S t, Seeds.Neat (t.move κ) → Fronts B X cn cs ct c (.turn κ S t) (code (κ, S, t)) := by
  apply Exists.intro
  refine ⟨fun κ S t neat Q τ R J K wa fix T W b fn fs ft u w H l hs => ?_, ?_⟩
  · have sz : (code (κ, S, t)).size = (code κ).size + ((code S).size + (code t).size + 1) + 1 := rfl
    let y := pair (code (κ, S, t)) w
    let g : Prog Q R (Option (t.move κ).Reply × Seat B τ) := (fun y => (some y.1.1, u.1, update u.2.1 (B.inner κ S) y.1.2, y.2)) <$> K.turn κ S t (u.2.1 (B.inner κ S)) u.2.2
    let f (o : Option (Start B)) : Prog Q R (Option (t.move κ).Reply × Seat B τ) := o.elim (pure (none, u)) fun x => if x.1.bad = S then g else pure (none, u)
    have e : front K (.turn κ S t) u = f (u.1.opened κ) := by
      simp only [front, f]; cases u.1.opened κ <;> simp [g]
    have o : Ev lib y (u.1.opened κ) asCode _ _ := ev_get (rd (.comp .fst (.comp .fst (.comp .snd .snd))) 7 hs.2.1.1) (rd (r := sized 513) (.comp .fst .fst) 3 ⟨rfl, size_name (B := B) κ⟩)
    have yes (x : Start B) (hx : u.1.opened κ = some x) (t₁ : Val) (p : asSet x.1.bad t₁) (same : x.1.bad = S) :
        Ex lib 0 J (pair (pair y (code x)) t₁) g (ending W b wa fix T) _ (ft (.turn κ S t) + 5815000) := id <| by
      subst same
      let z := pair (pair y (code x)) t₁
      have key : Ev lib z (κ, x.1.bad) (sized 914) (.pair (.comp .fst (.comp .fst (.comp .fst .fst))) (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst))))) 17 :=
        ⟨_, _, rfl, ⟨rfl, size_two B κ _⟩, le_rfl⟩
      have rec' := code_some (code_of_sized (evAfter (v := z) (c' := .pair .snd (.comp .fst (.comp .fst (.comp .fst .fst)))) (k := 9) ((coded_made B).spec lib κ _ _ p) rfl))
      have st : Ev lib z (u.2.1 (B.inner κ x.1.bad)) (fullState W) _ _ := (rd (E := lib) (v := z) (x := ()) (r := fun _ a => a = w.snd.snd.fst)
        (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst))))) 11 rfl).op .get key (k := 2 * 914) fun _ _ a b => by
          subst a; obtain ⟨rfl, b⟩ := b; exact ⟨hs.2.2.1 κ _, Nat.mul_le_mul_left 2 b⟩
      have run := Ex.from ((rd (E := lib) (v := z) (x := ()) (r := fun _ a => a = pair (code (κ, x.1.bad, t)) (pair wa (pair t₁ w.snd.snd.snd)))
        (.pair (.comp .fst (.comp .fst .fst)) (.pair (.comp .fst (.comp .fst (.comp .snd (.comp .fst .fst)))) (.pair .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst))))))))
        29 (by rw [← show w.fst.fst = wa from congrArg Val.fst hs.1])).two (rec'.two st)) fun _ ⟨_, _, e, a, _, s, e', a', a''⟩ => by
          subst e a e' a'
          exact (H.turn κ _ t _ s _ _ t₁ neat (by omega) (inner_sound (hs.2.1.2.1 κ x hx).2 κ) p a'' hs.2.2.2).after
            (c' := .pair (.comp .fst .fst) (.pair (.pair (.comp .fst (.comp .snd .fst)) (.pair (.comp .fst (.comp .snd (.comp .snd .fst))) (.comp .fst .snd)))
              (.pair (.comp .snd .snd) (.comp .snd (.comp .snd (.comp .snd .fst)))))) (k := 33) rfl
      exact (Ex.mapBy run fun r => (((rd (E := lib) (v := pair z r.w) (x := ()) (r := fun _ a => a = w.snd.snd.fst) (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))))) 13 rfl).op
        .put ((ev_up key).two (rd (x := ()) (r := fun _ a => a = r.w.fst.snd) (.comp .snd (.comp .fst .snd)) 5 rfl)) (z := update u.2.1 (B.inner κ x.1.bad) r.a.1.2) (r'' := stepped W) (k := 2 * 914)
          fun _ _ a ⟨_, _, e, ⟨b, b'⟩, d⟩ => by subst a e b d; exact ⟨stepped_put B hs.2.2.1 r.ok.1.2, Nat.mul_le_mul_left 2 b'⟩).keep fun s ps =>
        rd (w := pair (pair (num 1) r.w.fst.fst) (pair w.fst (pair w.snd.fst (pair s r.w.snd))))
          (.pair (.pair (.num 1) (.comp .fst (.comp .fst (.comp .snd .fst)))) (.pair (.comp .fst (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))))
            (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))))) (.pair .snd (.comp .snd (.comp .snd .fst)))))) 44
          ⟨⟨congrArg (pair (num 1)) r.ok.1.1.1, by have := r.ok.1.1.2; change 2 + r.w.fst.fst.size + 1 ≤ _; omega⟩, hs.1, hs.2.1, ps, r.ok.2⟩)).mono (fun _ _ => id) (by omega)
    rw [e]
    refine (ex_opt f (code_maybe o) (fun _ => Nilas.ex_pure (deny (ev_snd hs))) fun ⟨x, _, ok⟩ hx => by
      obtain rfl : _ = _ := ok
      exact Ex.from ((ev_id (r := fun _ a => a = pair y (code x)) (x := ()) rfl).two (evAfter (c' := .comp .fst .snd) (k := 3) ((bad_code B).spec lib x.1) rfl))
        fun _ ⟨_, t₁, e, a, p⟩ => by
          subst e a
          exact ex_if (ev_same (p := x.1.bad = S) (evAfter (c' := .snd) (k := 1) ((set_store G.N h.N).spec lib _ _ p) rfl)
            (rd (r := sized 400) (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))) 9 ⟨rfl, size_set (B := B) S⟩) ⟨code_inj, congrArg _⟩)
            (yes x hx t₁ p) fun _ => Nilas.ex_pure (deny (rd (.comp .snd (.comp .fst .fst)) 5 hs))).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by norm_num [size_log]; omega)
theorem vouch_made' : Made (kn + ks + 15000) fun c => ∀ κ i pk, Fronts B X cn cs ct c (.vouch κ i pk) (code (κ, i, pk)) := by
  apply Exists.intro
  refine ⟨fun κ i pk Q τ R J K wa fix T W b fn fs ft u w H l hs => ?_, ?_⟩
  · let y := pair (code (κ, i, pk)) w
    let f (o : Option (Start B)) := vouching K κ i pk u (o.bind fun x => (x.1.1 i).map (x, ·))
    let g (x : Start B) (o : Option (Fin B.n)) := vouching K κ i pk u (o.map (x, ·))
    have o : Ev lib y (u.1.opened κ) asCode _ _ := ev_get (rd (.comp .fst (.comp .fst (.comp .snd .snd))) 7 hs.2.1.1) (rd (r := sized 513) (.comp .fst .fst) 3 ⟨rfl, size_name (B := B) κ⟩)
    have yes (x : Start B) (hx : u.1.opened κ = some x) (j : Fin B.n) : Ex lib 0 J (pair (pair y (code x)) (code j)) (vouching K κ i pk u (some (x, j))) (ending W b wa fix T) _
        (fn + fs + 13000000 + 6200000 + 2 * W) := id <| by
      let z := pair (pair y (code x)) (code j)
      have sz : (code x).size = (code x.1).size + ((code x.2.1).size + (code x.2.2).size + 1) + 1 := rfl
      have lx := (hs.2.1.2.1 κ x hx).1
      have test : Ev lib z ((i, pk.encode ++ B.code (B.inner κ x.1.bad)) ∈ (u.2.1 (B.inner κ x.1.bad)).1.vouched) (sized 2) _ 12300000 :=
        ((evAfter (c' := .comp .fst (.comp .snd .fst)) (k := 5) ((bad_code B).spec lib x.1) rfl).keep fun t₁ p => by
          have k : Ev lib (pair z t₁) κ asCode _ _ := rd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 rfl
          have key := sized_of_code (code_pair k (code_of_sized (evAfter (c' := .snd) (k := 1) ((set_store G.N h.N).spec lib _ _ p) rfl))) (size_two B κ _)
          have st : Ev lib (pair z t₁) (u.2.1 (B.inner κ x.1.bad)).1.vouched asSet _ _ := ((rd (E := lib) (v := pair z t₁) (x := ()) (r := fun _ a => a = w.snd.snd.fst)
            (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))))) 13 rfl).op .get key (z := u.2.1 (B.inner κ x.1.bad)) (r'' := fullState W) (k := 2 * 914)
              fun _ _ a b => by subst a; obtain ⟨rfl, b⟩ := b; exact ⟨hs.2.2.1 κ _, Nat.mul_le_mul_left 2 b⟩).comp (c' := .comp .snd (.comp .snd .fst)) fun _ a => ⟨_, 5, rfl, a.1.2.2, le_rfl⟩
          have str := ev_join ((evAfter (v := pair z t₁) (c' := .comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst))))) (k := 11) (key_load.spec lib pk) rfl).comp
            (pkEncode_made.spec lib _)) (evAfter (c' := .pair .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))) (k := 11) ((coded_made B).spec lib κ _ _ p) rfl)
          have := str.bound; have := size_fin h.N i
          exact evMem (h := st) (h' := sized_of_code (b := 18000) (code_pair (rd (x := i) (.comp .fst (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst))))) 11 rfl) (code_of_sized str))
            (by change (code i).size + (code (pk.encode ++ B.code (B.inner κ x.1.bad))).size + 1 ≤ _; omega))).le (by decide +kernel)
      have all {d : Decidable ((i, pk.encode ++ B.code (B.inner κ x.1.bad)) ∈ (u.2.1 (B.inner κ x.1.bad)).1.vouched)} := @ex_if _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d _ _ test
        (fun _ => Ex.mapBy (f := fun y => (y.1, y.2, u.2)) (r' := ending W b wa fix T)
        (((signs_made B X cn cs ct).spec Q τ R J K wa fix T W b fn fs ft u.1 j (.inl x.1) pk x.2.1 (some (κ, i)) H (by change 1 + (code x.1).size + 1 ≤ _; omega) (by omega)).after
          (c' := .pair (.pair (.pair (.num 0) (.comp .fst (.comp .snd .fst))) (.pair (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))) (.comp .fst (.comp .snd (.comp .snd .fst)))))
            (.pair .snd (.comp .snd (.comp .fst (.comp .snd (.comp .fst .fst)))))) (k := 37) (by rw [← show w.fst.snd = fix by rw [hs.1]; rfl]; rfl))
          fun r => rd (.pair .snd (.comp .snd (.comp .fst (.comp .fst .fst)))) 9 (ending_of B hs r.ok)) fun _ => Nilas.ex_pure (deny (α := G.Γ.Sig) (rd (.comp .snd (.comp .fst .fst)) 5 hs))
      exact Ex.mono all (fun _ _ => id) (by omega)
    change Ex _ _ _ _ (f (u.1.opened κ)) _ _ _
    refine (ex_opt f (code_maybe o) (fun _ => Nilas.ex_pure (deny (α := G.Γ.Sig) (ev_snd hs))) fun ⟨x, _, ok⟩ hx => by
      obtain rfl : _ = _ := ok
      exact ex_opt (g x) (code_maybe (ev_nth (f := x.1.1) h.N (rd (.comp .fst (.comp .fst .snd)) 5 rfl) (rd (r := sized 8) (.comp .fst (.comp .snd (.comp .fst .fst))) 7 ⟨rfl, size_fin h.N i⟩)))
        (fun _ => Nilas.ex_pure (deny (α := G.Γ.Sig) (rd (.comp .snd .fst) 3 hs))) fun ⟨j, _, ok⟩ _ => by
          obtain rfl : _ = _ := ok
          exact yes x hx j).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by norm_num [size_log]; omega)
/-- The front on a move that is no query, on (the code of the move, the state). -/
theorem front_made : Made (4 * kn + 3 * ks + kt + 30000) fun c => ∀ x : Hashed.Move B X, ¬ x.isHash → Neat x → ∀ (Q τ : Type) (R : Q → Type) (J : Port Q R) (K : Kit B X Q R τ)
    wa fix (T : Rep τ) W b fn fs ft u w, Tools J K wa fix T W b fn fs ft cn cs ct → (code x).size ≤ W → seat W wa fix T u w →
    Ex lib 0 J (pair (code x) w) (front K x u) (ending W b wa fix T) c (2 * fn + fs + ft x + 2 ^ 25 + 2 ^ 6 * W) := by
  let onto (c : Code) : Code := .comp c (.pair (.comp .snd .fst) .snd)
  let cs' : List Code := [.num 0, .num 0, .num 0, .num 0, onto (open_made B X cn cs ct).code, onto (turn_made B X cn cs ct).code, onto (vouch_made' B X cn cs ct).code, onto (other_made B X cn cs ct).code, onto (sign_made B X cn cs ct).code]
  refine ⟨pick (.comp .fst .fst) cs' 0, fun x hx neat Q τ R J K wa fix T W b fn fs ft u w H l hs => ?_, by
    unfold cs' onto; exact Sized.out.trans (by norm_num [size_log]; omega)⟩
  have close (k : ℕ) {t c} (e : code x = pair (num k) t) (hk : k ≤ 8) (hc : cs'[k]? = some (onto c)) (F : Fronts B X cn cs ct c x t) :
      Ex lib 0 J (pair (code x) w) (front K x u) (ending W b wa fix T) (pick (.comp .fst .fst) cs' 0) (2 * fn + fs + ft x + 2 ^ 25 + 2 ^ 6 * W) := by
    have s : t.size ≤ W := by rw [e] at l; simp only [Val.size] at l; omega
    rw [e]
    have := Nat.size_le.2 (show k < 2 ^ 4 by omega)
    have := Nat.mul_le_mul (show k + 1 ≤ 9 by omega) (show 3 + 3 * k.size + 6 ≤ 21 by omega)
    exact (Ex.pick (tag := .comp .fst .fst) (m := 3) rfl hc ((F Q τ R J K wa fix T W b fn fs ft u w H s hs).after (k := 5) rfl)).mono (fun _ _ => id) (by omega)
  cases x <;> try exact absurd rfl hx
  exacts [close 4 rfl (by decide) rfl ((open_made B X cn cs ct).spec _), close 5 rfl (by decide) rfl ((turn_made B X cn cs ct).spec _ _ _ neat),
    close 6 rfl (by decide) rfl ((vouch_made' B X cn cs ct).spec _ _ _), close 7 rfl (by decide) rfl ((other_made B X cn cs ct).spec _ _ _ _),
    close 8 rfl (by decide) rfl ((sign_made B X cn cs ct).spec _ _)]
end Cost.Range.Lists
