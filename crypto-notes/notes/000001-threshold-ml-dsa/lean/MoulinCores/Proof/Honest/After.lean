import MoulinCores.Proof.Honest.Prepare
import MoulinCores.Proof.Honest.Keeps

/-! # The honest run after the message -/
noncomputable section
namespace MoulinCores.Honest
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} (v : Choices p) (S : Finset p.Party) (n : ℕ)

def topAll (msg : Bytes) : Adversary p (List High) := S.toList.mapM fun j => (·.getD 0) <$> ask (.act n (.top 0 j msg))
def stage : Adversary p Unit := do
  let r ← S.toList.mapM fun j => (·.getD (0, none)) <$> ask (.act n (.open 0 j (0, 0)))
  all S n (.tell 0 · (r.map (·.1)).sum ((r.getLastD (0, none)).2.elim 0 (·.1)))
def output (k : Public) (msg : Bytes) (w : High) : Adversary p (Option Sig) := do
  let hash := fun x : Bytes => call (R := Two (fun _ => Out) (Call.Reply (p := p))) (.inl x)
  let some (some z) ← ask (.act n (.ask 0)) | pure none
  let (ct, c) ← challengeOf hash (← digest hash k.pk msg) w
  let σ := signature k ct c w z
  pure (if ← accepts hash 55 k.pk msg σ then some σ else none)
def rest (k : Public) (msg : Bytes) (w : High) : Adversary p (Option Sig) := do
  all S n (.hear 0 · w)
  (List.range (p.last + 1)).forM fun _ => stage S n
  all S n (.release 0)
  output n k msg w
/-- The run from the message on. -/
def second (k : Public) (msg : Bytes) : Adversary p (Option Sig) := do rest S n k msg ((← topAll S n msg).getLastD 0)

theorem output_two (k : Public) (msg : Bytes) (w : High) : output (p := p) 2 k msg w = (do
    let hash := fun x : Bytes => call (R := Two (fun _ => Out) (Call.Reply (p := p))) (.inl x)
    let some (some z) ← ask (.act 2 (.ask 0)) | pure none
    let (ct, c) ← challengeOf hash (← digest hash k.pk msg) w
    let σ := signature k ct c w z
    pure (if ← accepts hash 55 k.pk msg σ then some σ else none)) := by
  refine congrArg (Bind.bind _) (funext fun r => ?_)
  rcases r with _ | _ | _ <;> rfl
theorem coordinate_eq (msg : Bytes) : coordinate v msg = ask .key >>= fun
    | some k => first v (crew v) >>= fun _ => second (crew v) 2 k msg
    | none => pure none := by
  simp only [coordinate, first, makeKit, makeNonce, makeTry, roundOn, second, rest, topAll, batch, output_two, bind_assoc, pure_bind]
  congr 1; funext k; cases k <;> rfl

/-- The steps of `coordinate` for the signers outside `C`, with nothing from those in `C`. -/
def solo (C : Finset p.Party) (msg : Bytes) : Adversary p (Option Sig) := ask .key >>= fun
  | some k => first v (hon v C) >>= fun _ => second (hon v C) 2 k msg
  | none => pure none

variable {v S n} {C : Finset p.Party} {cd : p.Slot → Option Name} {H : Bytes → Out} {key : Key} {N : Counts} {k : Public} {msg : Bytes}
theorem hon_nonempty (ok : p.Ok) (hC : #C ≤ p.f) : (hon v C).Nonempty :=
  sdiff_nonempty_of_card_lt_card (by have := ok.sizes.1; have := ok.sizes.2.2 v.crew; omega)
theorem keeps_all (n : ℕ) {x : p.Party → Act p} (h : ∀ j, Late (x j)) : Keeps H key N C (all S n x) :=
  .forM (fun j => (Keeps.act n (h j)).bind fun _ => .pure _) _
theorem keeps_output (w : High) : Keeps H key N C (output (p := p) n k msg w) := by
  refine (Keeps.act n (x := .ask 0) trivial).bind fun r => ?_
  rcases r with _ | _ | z
  · exact .pure _
  · exact .pure _
  · simp only [digest, challengeOf, accepts, verify, recompute, bind_assoc, pure_bind]
    repeat refine (Keeps.hash _).bind fun _ => ?_
    exact .pure _
theorem keeps_rest (w : High) : Keeps H key N C (rest S n k msg w) :=
  .bind (keeps_all n fun _ => by trivial) fun _ => .bind (.forM (fun _ => .bind (.mapM (fun _ => .map (.act n (by trivial)) _) _) fun _ =>
    keeps_all n fun _ => by trivial) _) fun _ => .bind (keeps_all n fun _ => by trivial) fun _ => keeps_output w

variable (n cd) in
/-- What a signer still holds before stage `s`. -/
def HoldsAt (s : ℕ) (x : Loc p) : Prop := x.held (.nonce (1, 0)) = some (.bound (n, 0)) ∧
  (∀ b, s ≤ p.stage b → x.held (.block ((cd b).getD (n, 0), b)) = some (.bound (n, 0))) ∧ (s ≤ p.last → x.held (.kit (0, 0)) = some .free)
variable (v n cd k) in
/-- The record before stage `s`. -/
def RecordAt (s : ℕ) (B : Book p) : Prop := B.key = some k ∧ (B.requests[n]? = some (reqAt v cd) ∧ B.requests[0]? = some (req v .kits)) ∧
  (∀ s', s ≤ s' → B.opens (n, 0) s' = fun _ => none) ∧ B.releases (n, 0) = (fun _ => none) ∧ (n, 0) ∉ B.asked ∧ B.tests = 0
theorem RecordAt.at2 {s : ℕ} {B : Book p} (h : RecordAt v n cd k s B) : B.requests[n]? = some (reqAt v cd) := h.2.1.1
variable (v C n cd k) in
/-- The book at the message, for the attempt of batch `n`. -/
def ReadyAt (B : Book p) : Prop := RecordAt v n cd k 0 B ∧ B.tops (n, 0) = (fun _ => none) ∧
  ∀ j ∈ hon v C, HoldsAt n cd 0 (loc B j) ∧ (loc B j).phase (n, 0) = some (.ready, { msg := [] })
abbrev Record (v : Choices p) (n : ℕ) (cd : Option Name) := RecordAt v n fun _ => cd
abbrev Ready (v : Choices p) (n : ℕ) (C : Finset p.Party) (cd : Option Name) := ReadyAt v n C fun _ => cd
theorem Prepared.ready {B : Book p} (h : Prepared v k C B) : Ready v 2 C none k B :=
  ⟨⟨h.1.1, by rw [h.2.1]; exact ⟨rfl, rfl⟩, fun _ _ => by rw [h.1.2.2.2.1], by rw [h.1.2.2.2.2.1], by simp [h.1.2.2.2.2.2.1], h.1.2.2.2.2.2.2⟩,
    by rw [h.1.2.2.1], fun l hl => ⟨⟨(h.2.2 l hl).2.1, fun b _ => (h.2.2 l hl).2.2.1 b, fun _ => (h.2.2 l hl).1⟩, (h.2.2 l hl).2.2.2⟩⟩
variable (n) in
/-- Top has changed the record of this attempt, the signed messages and the phases alone. -/
def Topped (B₀ B : Book p) : Prop := B = { B₀ with tops := B.tops, signed := B.signed, phase := B.phase } ∧
  B₀.signed ⊆ B.signed ∧ ∀ a, a ≠ (n, 0) → B.tops a = B₀.tops a

theorem det_topAll {B : Book p} (h : ReadyAt v n C cd k B) (ne : (hon v C).Nonempty) (V : Vault p) :
    ∃ B' o, Det H key N C V (topAll (hon v C) n msg) B B' o ∧ o.getLastD 0 = (V.tries (n, 0)).arc ∧ msg ∈ B'.signed ∧ RecordAt v n cd k 0 B' ∧ Topped n B B' ∧
      ∀ j ∈ hon v C, HoldsAt n cd 0 (loc B' j) ∧ (loc B' j).phase (n, 0) = some (.topped, { msg }) := by
  obtain ⟨B', o, ⟨i, fr, last⟩, s⟩ := Det.mapM (H := H) (key := key) (N := N) (C := C) (V := V)
    (Inv := fun d o B' => (fun B => Round (hon v C) (fun d B => RecordAt v n cd k 0 B ∧ ∀ l, B.tops (n, 0) l = if l ∈ d then some msg else none)
      (fun x => HoldsAt n cd 0 x ∧ x.phase (n, 0) = some (.ready, { msg := [] })) (fun x => HoldsAt n cd 0 x ∧ x.phase (n, 0) = some (.topped, { msg })) d B) B' ∧
      Topped n B B' ∧ ((∀ l ∈ hon v C, l ∈ d) → o.getLastD 0 = (V.tries (n, 0)).arc ∧ msg ∈ B'.signed))
    (f := fun j => (·.getD 0) <$> ask (.act n (.top 0 j msg))) (hon v C).toList [] []
    (fun d j rest o B e ⟨i, fr, _⟩ => by
      obtain ⟨hj, hd, -⟩ := split_toList e
      have hl := (i.2 j hj).2 hd
      have tops (l) : update (B.tops (n, 0)) j (some msg) l = if l ∈ d ++ [j] then some msg else none := by
        by_cases e : l = j <;> simp [e, i.1.2]
      let B₁ : Book p := { B.setPhase j (n, 0) (some (.topped, { msg })) with tops := update B.tops (n, 0) (update (B.tops (n, 0)) j (some msg)) }
      have next (sg : List Bytes) := i.next (j := j) (B' := { B₁ with signed := sg }) ⟨i.1.1, fun l => by simp only [B₁, update_self, tops]⟩
        ⟨by simpa [loc, B₁, Book.setPhase, HoldsAt] using hl.1, by simp [loc, B₁, Book.setPhase]⟩ fun l hl => loc_setPhase B hl _ _
      have fr' (sg : List Bytes) (hs : B.signed ⊆ sg) : Topped n _ { B₁ with signed := sg } :=
        ⟨by simp only [B₁, Book.setPhase]; rw [fr.1], fun _ h => hs (fr.2.1 h), fun a ha => by simp only [B₁, update_of_ne ha, fr.2.2 a ha]⟩
      have ready : (B.phase j (n, 0)).map (·.1) = some .ready := by have := hl.2; simp only [loc] at this; rw [this]; rfl
      by_cases all : ∀ l ∈ hon v C, l ∈ d ++ [j]
      · refine ⟨_, _, ⟨next (msg :: B.signed), fr' _ (List.subset_cons_self _ _), fun _ => ⟨by simp, by simp⟩⟩, Det.map (a := some (V.tries (n, 0)).arc) (.step ?_) _⟩
        rw [step_act i.1.1.1 i.1.1.at2, Book.act]
        simp only [if_pos ready]
        rw [if_pos (fun l hl => by rw [tops, if_pos (all l hl)]), Functor.map_map, map_eq_pure_bind, law_vault rfl]
        rfl
      · refine ⟨_, _, ⟨next B.signed, fr' _ fun _ h => h, fun h => absurd h all⟩, Det.map (a := some (onSlots {b | j ∈ p.openers v.crew b ∧
          ∀ l ∈ p.openers v.crew b \ C, update (B.tops (n, 0)) j (some msg) l = some msg} (V.tries (n, 0)).arc)) (.step ?_) _⟩
        rw [step_act i.1.1.1 i.1.1.at2, Book.act]
        simp only [if_pos ready]
        rw [if_neg (fun h => all fun l hl => by
          have := h l hl; rw [tops] at this; by_contra m; rw [if_neg m] at this; cases this),
          Functor.map_map, map_eq_pure_bind, law_vault rfl]
        rfl)
    (B := B) ⟨.start ⟨h.1, fun l => by simp [h.2.1]⟩ h.2.2, ⟨rfl, fun _ h => h, fun _ _ => rfl⟩,
      fun a => by obtain ⟨j, hj⟩ := ne; simpa using a j hj⟩
  have := last fun l hl => by simpa using hl
  exact ⟨B', o, s, by simpa using this.1, this.2, i.done.1.1, fr, i.done.2⟩

variable (H key msg) in
/-- The challenge of the true `w₁`. -/
def chal (V : Vault p) (n : ℕ := 2) : Chal := sampleInBall (H (commitment H key.pub.pk msg (V.tries (n, 0)).arc))
variable (n key msg) in
/-- The true view before stage `s`. -/
def view (V : Vault p) (c : Chal) (s : ℕ) : View :=
  { msg, top := (V.tries (n, 0)).arc, chal := c
    low := fun l => if p.stage (p.slot l) < s then V.low key (n, 0) c l else 0 }
variable (n key msg) in
/-- The true view at Release. -/
def lastView (V : Vault p) (c : Chal) : View := { view n key msg V c (p.last + 1) with mask := V.masked key (n, 0) (view n key msg V c p.last) }
variable (n key msg) in
/-- Where a signer stands before stage `s`, or before Release. -/
def phaseAt (V : Vault p) (c : Chal) (s : ℕ) : Phase × View := if s = p.last + 1 then (.releasing, lastView n key msg V c) else (.before s, view n key msg V c s)
variable (v C n cd key msg) in
def BeforeAt (V : Vault p) (c : Chal) (s : ℕ) (B : Book p) : Prop :=
  RecordAt v n cd key.pub s B ∧ ∀ j ∈ hon v C, HoldsAt n cd s (loc B j) ∧ (loc B j).phase (n, 0) = some (phaseAt n key msg V c s)

abbrev Before (v : Choices p) (n : ℕ) (C : Finset p.Party) (cd : Option Name) := BeforeAt v n C fun _ => cd

variable {V : Vault p} {c : Chal}
theorem det_hear {B : Book p} (h : RecordAt v n cd key.pub 0 B) (hl : ∀ j ∈ hon v C, HoldsAt n cd 0 (loc B j) ∧ (loc B j).phase (n, 0) = some (.topped, { msg }))
    (ec : chal H key msg V n = c) (hc : Admitted c) :
    ∃ B', Det H key N C V (all (hon v C) n (.hear 0 · (V.tries (n, 0)).arc)) B B' () ∧ BeforeAt v n C cd key msg V c 0 B' := by
  obtain ⟨B', i, s⟩ := Det.forM (H := H) (key := key) (N := N) (C := C) (V := V)
    (Inv := Round (hon v C) (fun _ => RecordAt v n cd key.pub 0) (fun x => HoldsAt n cd 0 x ∧ x.phase (n, 0) = some (.topped, { msg }))
      fun x => HoldsAt n cd 0 x ∧ x.phase (n, 0) = some (phaseAt n key msg V c 0))
    (f := fun j => ask (.act n (.hear 0 j (V.tries (n, 0)).arc)) >>= fun _ => pure ()) (hon v C).toList []
    (fun d j rest B e i => by
      obtain ⟨hj, hd, -⟩ := split_toList e
      have hl := (i.2 j hj).2 hd
      refine ⟨B.setPhase j (n, 0) (some (phaseAt n key msg V c 0)), i.next i.1 ⟨hl.1, by simp [loc, Book.setPhase]⟩ fun l hl => loc_setPhase B hl _ _,
        Det.bind (a := some ()) (.step ?_) (.pure _ _ _)⟩
      rw [step_act i.1.1 i.1.at2, Book.act]
      simp only [show B.phase j (n, 0) = _ from hl.2, digest, challengeOf, bind_assoc, pure_bind, law_hash]
      rw [show sampleInBall (H (take 48 (H (take 64 (H (take 64 (H key.pub.pk.encode) ++ msg)) ++ w1Encode (V.tries (n, 0)).arc)))) = c from ec,
        if_pos hc]
      rfl)
    (.start h hl)
  exact ⟨B', s, i.done⟩

theorem masked_congr {a : Name} {u u' : View} (h : u.chal = u'.chal) (h' : u.kit = u'.kit) : V.masked key a u = V.masked key a u' := by
  simp only [Vault.masked, h, h']
theorem last_elim (o : List (Vec 6 Fq × Option (Fp × Prop × Option Dither))) (a D x) :
    ((o ++ [(a, some (D, x))]).getLastD (0, none)).2.elim 0 (·.1) = D := by simp
theorem kit_view (s : ℕ) : (if s = p.last then { view n key msg V c s with kit := (0, 0) } else view n key msg V c s) = view n key msg V c s := by
  split_ifs <;> rfl

theorem det_stage (ok : p.Ok) (hC : #C ≤ p.f) {s : ℕ} (hs : s ≤ p.last) {B : Book p} (h : BeforeAt v n C cd key msg V c s B)
    (hw : ∀ i, p.Inside i (V.low key (n, 0) c i)) :
    ∃ B', Det H key N C V (stage (hon v C) n) B B' () ∧ BeforeAt v n C cd key msg V c (s + 1) B' := by
  set ψ := V.low key (n, 0) c with hψ
  set u := view n key msg V c s with hu
  have ph : phaseAt n key msg V c s = (.before s, u) := if_neg (by omega)
  have sub (b : p.Slot) := (ok.openers v.crew b).1
  have ne : (hon v C).Nonempty := hon_nonempty ok hC
  obtain ⟨B₁, o, ⟨i₁, sum₁, last₁⟩, s₁⟩ := Det.mapM (H := H) (key := key) (N := N) (C := C) (V := V)
    (Inv := fun d o B => Round (hon v C) (fun d B => RecordAt v n cd key.pub (s + 1) B ∧ ∀ l, B.opens (n, 0) s l = if l ∈ d then some u else none)
      (fun x => HoldsAt n cd s x ∧ x.phase (n, 0) = some (.before s, u)) (fun x => HoldsAt n cd (s + 1) x ∧ x.phase (n, 0) = some (.after s, u)) d B ∧
      (o.map Prod.fst).sum = onSlots {b | p.stage b = s ∧ ∀ l ∈ p.openers v.crew b \ C, l ∈ d} ψ ∧
      (s = p.last → (∀ l ∈ hon v C, l ∈ d) → (o.getLastD (0, none)).2.elim 0 (·.1) = V.masked key (n, 0) u))
    (f := fun j => (·.getD (0, none)) <$> ask (.act n (.open 0 j (0, 0)))) (hon v C).toList [] []
    (fun d j rest o B e ⟨i, sum, _⟩ => by
      obtain ⟨hj, hd, -⟩ := split_toList e
      have hl := (i.2 j hj).2 hd
      have opens (l) : update (B.opens (n, 0) s) j (some u) l = some u ↔ l ∈ d ++ [j] := by
        by_cases e : l = j <;> simp [e, i.1.2]
      let Spent (y : Item p) := (∃ b, p.stage b = s ∧ y = .block ((reqAt v cd).blockAt n 0 b)) ∨ s = p.last ∧ y = .kit (0, 0)
      let B₁ : Book p := { (B.mark j Spent .spent).setPhase j (n, 0) (some (.after s, u)) with
        opens := update B.opens (n, 0) (update (B.opens (n, 0)) s (update (B.opens (n, 0) s) j (some u))) }
      have held : HoldsAt n cd (s + 1) (loc B₁ j) := by
        refine ⟨by simpa [loc, B₁, Book.setPhase, Book.mark, Spent] using hl.1.1, fun b hb => ?_, fun hk => ?_⟩
        · have := hl.1.2.1 b (by omega)
          simp only [loc, B₁, Book.setPhase, Book.mark, update_self] at this ⊢
          rw [if_neg, this]
          rintro (⟨b', e, e'⟩ | ⟨-, e'⟩)
          · obtain rfl : b = b' := congrArg Prod.snd (Item.block.inj e'); omega
          · cases e'
        · have := hl.1.2.2 hs
          simp only [loc, B₁, Book.setPhase, Book.mark, update_self] at this ⊢
          rw [if_neg, this]
          rintro (⟨b', e, e'⟩ | ⟨e, -⟩)
          · cases e'
          · omega
      have next := i.next (j := j) (B' := B₁)
        ⟨⟨i.1.1.1, i.1.1.2.1, fun s' hs' => by simpa [B₁, update_of_ne (show s' ≠ s by omega)] using i.1.1.2.2.1 s' hs', i.1.1.2.2.2⟩,
          fun l => by by_cases e : l = j <;> simp [B₁, e, i.1.2]⟩
        ⟨held, by simp [loc, B₁, Book.setPhase]⟩
        fun l hl => (loc_setPhase _ hl _ _).trans (loc_mark B hl _ _)
      let now : Finset p.Slot := {b | p.stage b = s ∧ j ∈ p.openers v.crew b ∧
        ∀ l ∈ p.openers v.crew b \ C, update (B.opens (n, 0) s) j (some u) l = some u}
      have sum' (x : Option (Fp × Prop × Option Dither)) : ((o ++ [(onSlots now ψ, x)]).map Prod.fst).sum = onSlots {b | p.stage b = s ∧ ∀ l ∈ p.openers v.crew b \ C, l ∈ d ++ [j]} ψ := by
        funext l
        simp only [List.map_append, List.sum_append, sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Pi.add_apply,
          onSlots, now, mem_filter, mem_univ, true_and, opens]
        by_cases a : j ∈ p.openers v.crew (p.slot l)
        · rw [if_neg (c := _ ∧ ∀ x ∈ _, x ∈ d) fun h => hd (h.2 j (mem_sdiff.2 ⟨a, (mem_sdiff.1 hj).2⟩)), zero_add]; simp only [a, true_and]
        · rw [if_neg (c := _ ∧ j ∈ _ ∧ _) fun h => a h.2.1, add_zero]
          refine if_congr (and_congr_right fun _ => forall₂_congr fun x hx => ?_) rfl rfl
          simp [show x ≠ j from fun e => a (e ▸ (mem_sdiff.1 hx).1)]
      have can : (∀ b, p.stage b = s → B.held j (.block ((reqAt v cd).blockAt n 0 b)) = some (.bound (n, 0))) ∧
          (s = p.last → B.Free j (reqAt v cd).crew (.kit (0, 0))) :=
        ⟨fun b hb => hl.1.2.1 b hb.ge, fun _ => ⟨hl.1.2.2 hs, req v .kits, i.1.1.2.1.2, rfl, fun _ _ => rfl⟩⟩
      by_cases all : s = p.last ∧ ∀ l ∈ hon v C, l ∈ d ++ [j]
      · let r := (onSlots now ψ, some (V.masked key (n, 0) u, u.Early (p := p) (V.tries (n, 0)).arc ψ,
          if ∀ i, p.Inside i (ψ i) then some (V.tries (n, 0)).dither else none))
        refine ⟨B₁, r, ⟨next, sum' _, fun _ _ => last_elim _ _ _ _⟩, Det.map (a := some r) (.step ?_) _⟩
        rw [step_act i.1.1.1 i.1.1.at2, Book.act]
        have kv : (if s = p.last then { u with kit := (0, 0) } else u) = u := kit_view s
        simp only [show B.phase j (n, 0) = _ from hl.2, if_pos can, map_bind]
        rw [kv, law_vault rfl, if_pos ⟨all.1, fun l hl => (opens l).2 (all.2 l hl)⟩]
        simp only [map_bind]
        rw [law_vault rfl, law_vault rfl]
        rfl
      · refine ⟨B₁, (onSlots now ψ, none), ⟨next, sum' _, fun a b => absurd ⟨a, b⟩ all⟩, Det.map (a := some (onSlots now ψ, none)) (.step ?_) _⟩
        rw [step_act i.1.1.1 i.1.1.at2, Book.act]
        have kv : (if s = p.last then { u with kit := (0, 0) } else u) = u := kit_view s
        simp only [show B.phase j (n, 0) = _ from hl.2, if_pos can, map_bind]
        rw [kv, law_vault rfl, if_neg fun h => all ⟨h.1, fun l hl => (opens l).1 (h.2 l hl)⟩]
        rfl)
    (B := B) ⟨.start ⟨⟨h.1.1, h.1.2.1, fun s' hs' => h.1.2.2.1 s' (by omega), h.1.2.2.2⟩, fun l => by simp [h.1.2.2.1 s le_rfl]⟩
      fun l hl => ph ▸ h.2 l hl, by
        funext l
        obtain ⟨x, hx⟩ := sdiff_nonempty_of_card_lt_card (s := C) (lt_of_le_of_lt hC (ok.openers v.crew (p.slot l)).2)
        simp only [List.map_nil, List.sum_nil, Pi.zero_apply, onSlots, mem_filter]
        rw [if_neg fun h => by simpa using h.2.2 x hx], fun _ a => by obtain ⟨j, hj⟩ := ne; simpa using a j hj⟩
  simp only [List.nil_append] at sum₁ last₁
  have told (l) (hl : p.stage (p.slot l) = s) : (o.map (·.1)).sum l = ψ l := by
    rw [sum₁, onSlots, if_pos (by simpa using ⟨hl, fun x hx hx' => ⟨sub _ hx, hx'⟩⟩)]
  have low : (fun l => if p.stage (p.slot l) = s then (o.map (·.1)).sum l else u.low l) = (view n key msg V c (s + 1)).low := by
    funext l
    simp only [hu, view, ← hψ]
    by_cases a : p.stage (p.slot l) = s
    · rw [if_pos a, told l a, if_pos (by omega)]
    · rw [if_neg a]; exact if_congr (by omega) rfl rfl
  obtain ⟨B₂, i₂, s₂⟩ := Det.forM (H := H) (key := key) (N := N) (C := C) (V := V)
    (Inv := Round (hon v C) (fun _ => RecordAt v n cd key.pub (s + 1)) (fun x => HoldsAt n cd (s + 1) x ∧ x.phase (n, 0) = some (.after s, u))
      fun x => HoldsAt n cd (s + 1) x ∧ x.phase (n, 0) = some (phaseAt n key msg V c (s + 1)))
    (f := fun j => ask (.act n (.tell 0 j (o.map (·.1)).sum ((o.getLastD (0, none)).2.elim 0 (·.1)))) >>= fun _ => pure ()) (hon v C).toList []
    (fun d j rest B e i => by
      obtain ⟨hj, hd, -⟩ := split_toList e
      have hl := (i.2 j hj).2 hd
      refine ⟨B.setPhase j (n, 0) (some (phaseAt n key msg V c (s + 1))), i.next i.1 ⟨hl.1, by simp [loc, Book.setPhase]⟩
        fun l hl => loc_setPhase B hl _ _, Det.bind (a := some ()) (.step ?_) (.pure _ _ _)⟩
      rw [step_act i.1.1 i.1.at2, Book.act]
      simp only [show B.phase j (n, 0) = _ from hl.2, low]
      rw [if_pos fun l hl => told l hl ▸ hw l]
      by_cases a : s = p.last
      · rw [if_pos a, last₁ a fun l hl => by simpa using hl, phaseAt, if_pos (by omega)]; subst a; rfl
      · rw [if_neg a, phaseAt, if_neg (by omega)]; rfl)
    (.start i₁.done.1.1 i₁.done.2)
  exact ⟨B₂, s₁.bind s₂, i₂.done⟩

theorem det_stages (ok : p.Ok) (hC : #C ≤ p.f) {B : Book p} (h : BeforeAt v n C cd key msg V c 0 B) (hw : ∀ i, p.Inside i (V.low key (n, 0) c i)) :
    ∃ B', Det H key N C V ((List.range (p.last + 1)).forM fun _ => stage (hon v C) n) B B' () ∧ BeforeAt v n C cd key msg V c (p.last + 1) B' := by
  obtain ⟨B', i, s⟩ := Det.forM (H := H) (key := key) (N := N) (C := C) (V := V) (Inv := fun d => BeforeAt v n C cd key msg V c d.length)
    (f := fun _ => stage (hon v C) n) (List.range (p.last + 1)) [] (fun d j rest B e i => by
      have := congrArg List.length e
      obtain ⟨B', s, i'⟩ := det_stage (N := N) (C := C) ok hC (by simp at this; omega) i hw
      exact ⟨B', by simpa using i', s⟩) h
  exact ⟨B', s, by simpa using i⟩

theorem lastView_low (ok : p.Ok) : (lastView n key msg V c).low = V.low key (n, 0) c :=
  funext fun l => if_pos (Nat.lt_succ_of_le (ok.stages _))

theorem det_release (ok : p.Ok) (hC : #C ≤ p.f) {B : Book p} (h : BeforeAt v n C cd key msg V c (p.last + 1) B) :
    ∃ B', Det H key N C V (all (hon v C) n (.release 0)) B B' () ∧ B'.key = some key.pub ∧ B'.requests[n]? = some (reqAt v cd) ∧ (n, 0) ∉ B'.asked ∧
      B'.tests = 0 ∧ B'.agreed (n, 0) = some (lastView n key msg V c) := by
  set u := lastView n key msg V c with hu
  have ne : (hon v C).Nonempty := hon_nonempty ok hC
  obtain ⟨B', i, s⟩ := Det.forM (H := H) (key := key) (N := N) (C := C) (V := V)
    (Inv := Round (hon v C) (fun d B => B.key = some key.pub ∧ B.requests[n]? = some (reqAt v cd) ∧ (n, 0) ∉ B.asked ∧ B.tests = 0 ∧
        (∀ l, B.releases (n, 0) l = if l ∈ d then some u else none) ∧ ((∀ l ∈ hon v C, l ∈ d) → B.agreed (n, 0) = some u))
      (fun x => x.held (.nonce (1, 0)) = some (.bound (n, 0)) ∧ x.phase (n, 0) = some (.releasing, u)) fun _ => True)
    (f := fun j => ask (.act n (.release 0 j)) >>= fun _ => pure ()) (hon v C).toList []
    (fun d j rest B e i => by
      obtain ⟨hj, hd, -⟩ := split_toList e
      have hl := (i.2 j hj).2 hd
      obtain ⟨g1, g2, g3, g4, g5, -⟩ := i.1
      have rel (l) : update (B.releases (n, 0)) j (some u) l = if l ∈ d ++ [j] then some u else none := by
        by_cases e : l = j <;> simp [e, g5]
      let B₁ : Book p := { (B.mark j (· = .nonce (1, 0)) .spent).close j (n, 0) with
        releases := update B.releases (n, 0) (update (B.releases (n, 0)) j (some u)) }
      have others (l) (hl : l ≠ j) : loc B₁ l = loc B l := (loc_close _ hl _).trans (loc_mark B hl _ _)
      have can : B.held j (.nonce ((reqAt v cd).nonce 0)) = some (.bound (n, 0)) := hl.1
      by_cases all : ∀ l ∈ hon v C, l ∈ d ++ [j]
      · refine ⟨{ B₁ with agreed := update B.agreed (n, 0) (some u) },
          i.next ⟨g1, g2, g3, g4, fun l => by simp only [B₁, update_self, rel], fun _ => by simp⟩ trivial others,
          Det.bind (a := some (some (u.top = (V.tries (n, 0)).arc ∧ u.low = V.low key (n, 0) u.chal ∧ u.mask = V.masked key (n, 0) u)))
            (.step ?_) (.pure _ _ _)⟩
        rw [step_act g1 g2, Book.act]
        simp only [show B.phase j (n, 0) = _ from hl.2, if_pos can]
        rw [if_pos fun l hl => by rw [rel, if_pos (all l hl)], map_bind, law_vault rfl,
          if_pos ⟨rfl, lastView_low ok, masked_congr rfl rfl⟩]
        rfl
      · refine ⟨B₁, i.next ⟨g1, g2, g3, g4, fun l => by simp only [B₁, update_self, rel], fun h => absurd h all⟩ trivial others,
          Det.bind (a := some none) (.step ?_) (.pure _ _ _)⟩
        rw [step_act g1 g2, Book.act]
        simp only [show B.phase j (n, 0) = _ from hl.2, if_pos can]
        rw [if_neg fun h => all fun l hl => by
          have := h l hl; rw [rel] at this; by_contra m; rw [if_neg m] at this; cases this]
        rfl)
    (.start ⟨h.1.1, h.1.at2, h.1.2.2.2.2.1, h.1.2.2.2.2.2, fun l => by simp [h.1.2.2.2.1], fun a => by obtain ⟨j, hj⟩ := ne; simpa using a j hj⟩
      fun l hl => ⟨(h.2 l hl).1.1, (h.2 l hl).2.trans (congrArg some (if_pos rfl))⟩)
  obtain ⟨⟨g1, g2, g3, g4, -, g6⟩, -⟩ := i.done
  exact ⟨B', s, g1, g2, g3, g4, g6 fun l hl => by simpa using hl⟩

variable (H key msg) in
/-- The signature of the values in the vault. -/
def sigOf (V : Vault p) (n : ℕ := 2) : Sig := signature key.pub (commitment H key.pub.pk msg (V.tries (n, 0)).arc) (chal H key msg V n) (V.tries (n, 0)).arc
  (modq ((V.tries (n, 0)).noise.1 + scale (chal H key msg V n) key.2.1))

theorem det_accepts {pk : PK} {σ : Sig} (hv : Valid H pk msg σ) (B : Book p) :
    Det H key N C V (accepts (fun x : Bytes => call (R := Two (fun _ => Out) (Call.Reply (p := p))) (.inl x)) 55 pk msg σ) B B True := by
  simp only [digest, accepts, verify, recompute, bind_assoc, pure_bind]
  repeat refine (Det.hash V _ _).bind ?_
  exact Prog.ret.inj hv ▸ .pure _ _ _

theorem det_output {B : Book p} (g1 : B.key = some key.pub) (g2 : B.requests[n]? = some (reqAt v cd)) (g3 : (n, 0) ∉ B.asked) (g4 : B.tests = 0)
    (ec : chal H key msg V n = c) (g5 : B.agreed (n, 0) = some (lastView n key msg V c)) (hN : 1 ≤ N.tests)
    (hb : (V.kits (0, 0)).Passes p.k (V.masked key (n, 0) { msg, chal := c, kit := (0, 0) }))
    (hv : Valid H key.pub.pk msg (sigOf H key msg V n)) :
    ∃ B', Det H key N C V (output n key.pub msg (V.tries (n, 0)).arc) B B' (some (sigOf H key msg V n)) := by
  refine ⟨{ B with asked := insert (n, 0) B.asked, tests := B.tests + 1 }, Det.bind (a := some (some (sigOf H key msg V n).z))
    (B' := { B with asked := insert (n, 0) B.asked, tests := B.tests + 1 }) (.step ?_) ?_⟩
  · have e : (lastView n key msg V c).mask = V.masked key (n, 0) { msg, chal := c, kit := (0, 0) } := masked_congr rfl rfl
    have hb' : (V.kits (lastView n key msg V c).kit).Passes p.k (lastView n key msg V c).mask := by rw [e]; exact hb
    rw [step_act g1 g2, Book.act]
    simp only [g5]
    rw [if_pos ⟨g3, by omega⟩, Functor.map_map, map_eq_pure_bind,
      law_vault (r := some (modq ((V.tries (n, 0)).noise.1 + scale c key.2.1)))
        (congrArg (fun x => Pure.pure (x, V)) (if_pos hb')), ← ec]
    rfl
  · simp only [digest, challengeOf, bind_assoc, pure_bind]
    iterate 4 refine (Det.hash V _ _).bind ?_
    refine (det_accepts hv _).bind ?_
    rw [if_pos trivial]
    exact .pure _ _ _

/-- If all tests pass on the values in the vault, the run after Top gives their signature. -/
theorem det_rest (ok : p.Ok) (hC : #C ≤ p.f) (hN : 1 ≤ N.tests) {B : Book p} (h : RecordAt v n cd key.pub 0 B)
    (hl : ∀ j ∈ hon v C, HoldsAt n cd 0 (loc B j) ∧ (loc B j).phase (n, 0) = some (.topped, { msg })) (hc : Admitted (chal H key msg V n))
    (hw : ∀ i, p.Inside i (V.low key (n, 0) (chal H key msg V n) i))
    (hb : (V.kits (0, 0)).Passes p.k (V.masked key (n, 0) { msg, chal := chal H key msg V n, kit := (0, 0) }))
    (hv : Valid H key.pub.pk msg (sigOf H key msg V n)) :
    ∃ B', Det H key N C V (rest (hon v C) n key.pub msg (V.tries (n, 0)).arc) B B' (some (sigOf H key msg V n)) := by
  obtain ⟨B₁, s₁, h₁⟩ := det_hear (N := N) (C := C) h hl rfl hc
  obtain ⟨B₂, s₂, h₂⟩ := det_stages (N := N) (C := C) ok hC h₁ hw
  obtain ⟨B₃, s₃, g1, g2, g3, g4, g5⟩ := det_release (N := N) (C := C) ok hC h₂
  obtain ⟨B₄, s₄⟩ := det_output g1 g2 g3 g4 rfl g5 hN hb hv
  exact ⟨B₄, s₁.bind (s₂.bind (s₃.bind s₄))⟩

end MoulinCores.Honest
