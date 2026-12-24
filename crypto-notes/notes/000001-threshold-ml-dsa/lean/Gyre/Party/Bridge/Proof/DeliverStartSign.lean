import Gyre.Party.Bridge.Proof.DeliverLaws
/-! # Signatures in a delivery, and the message attest -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest Primitives Seeds Service Book)
open Gyre.Keyed.Typed (In Node Code Record Sent drive Use)
variable {p : Setup} {κ : Fixed} {α β : Type} {gt : (x : In p (prims κ)) → x.Out} {gp : Table} {z : Seeds p.N (prims κ)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {w : World p κ}
  {v : Drawn.Vault p} {c : Committee} {c₀ : Record p (prims κ)} {wl : Drawn.Wallet p}

theorem digestOf_digestBytes (e : Digest) : digestOf (digestBytes e) = e := by
  funext i; rw [digestOf, List.getD_eq_getElem _ _ (by simp)]; exact List.getElem_ofFn _
theorem digestBytes_digestOf {b : Bytes} (h : b.length = 64) : digestBytes (digestOf b) = b :=
  List.ext_getElem (by simp [h]) fun i _ h' => (List.getElem_ofFn _).trans (List.getD_eq_getElem _ _ h')
theorem drop_enc (u : Use) (e : Digest) : (enc (u, e)).drop ((enc (u, e)).length - 64) = digestBytes e := by
  have : enc (u, e) = (0 :: byte (text (useText u)).length :: text (useText u)) ++ digestBytes e := rfl
  rw [this, List.length_append, length_digestBytes, Nat.add_sub_cancel, List.drop_left]
theorem short_text (u : Use) : (text (useText u)).length ≤ 255 := by cases u <;> decide
/-- The member signs with the coins of the move. -/
theorem sign_eq {id : Identity} {t : TProc p κ} (h : Owns z id t) (fit : w.Fits sign) (i b) (u : Use) (e : Digest) :
    id.sign (Drawn.oracles κ (glued κ wd gt gp) c v i wl sign) (useText u) (digestBytes e) =
      signWith z w.R b t.party (enc (u, e)) := by
  rw [signWith, fit]
  dsimp only
  rw [coinsOf, drop_enc, ← h]
  exact if_pos (short_text u)
theorem Gives.noteSig (k b) (hb : b.length + 1 < 2 ^ 64) : Gives gt gp z H E sign (noteSig κ wd k b) w ((seen κ gt gp).digest k b)
    { w with d := { w.d with
      signed := (byte k :: b, (seen κ gt gp).digest k b) :: w.d.signed
      twin := w.d.twin || decide (∃ e ∈ w.d.signed, e.1 ≠ byte k :: b ∧ e.2 = (seen κ gt gp).digest k b) } } := by
  refine (dig k b).bind ((modify _).bind ?_)
  dsimp only
  rw [if_pos (by simpa using hb)]
  exact pure _
theorem Gives.moveThen {mv o d s s' b b' R a w'} {f : Sent p (prims κ) → Tr p κ α}
    (h : lawC gt z R (drive enc (mat E) su H E z.public mv s) b = .pure ((o, s'), b'))
    (k : Gives gt gp z H E sign (f o) ⟨d, s', b', R⟩ a w') : Gives gt gp z H E sign (moveT κ mv >>= f) ⟨d, s, b, R⟩ a w' :=
  (Gives.move (w := ⟨d, s, b, R⟩) h).bind k
/-- A new text with a new digest keeps the digests of the move apart. -/
theorem nodup_noted {l : List (Bytes × Bytes)} {t y : Bytes} {tw : Bool} (old : tw = false → (l.map (·.2)).Nodup) (new : ∀ e ∈ l, e.1 ≠ t)
    (h : (tw || decide (∃ e ∈ l, e.1 ≠ t ∧ e.2 = y)) = false) : (((t, y) :: l).map (·.2)).Nodup := by
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_exists, not_and] at h
  refine List.nodup_cons.2 ⟨fun m => ?_, old h.1⟩
  obtain ⟨e, he, q⟩ := List.mem_map.1 m
  exact h.2 e he (new e he) q

theorem Noted.length {l₀ x} {w : World p κ} (h : Noted gt gp l₀ x w) {l : List (Party p × Bytes)}
    (k : (l.map fun e => e.2.drop (e.2.length - 64)).Perm (w.d.signed.map (·.2))) : ∀ e ∈ l, (e.2.drop (e.2.length - 64)).length = 64 := fun e he => by
  obtain ⟨a, ha, q⟩ := List.mem_map.1 (k.subset (List.mem_map_of_mem he))
  rw [← q, (h.past a ha).1]; exact List.length_ofFn
theorem attests : Attests := by
  intro p κ gt gp z H E sign v c c₀ l₀ n x wl w y t id b _ _ h hid
  have stay (a) (g : Gives gt gp z H E sign (attestT κ wd y b) w a w) : ∃ a' d' b', Gives gt gp z H E sign (attestT κ wd y b) w a' ⟨d', w.s, b', w.R⟩ ∧
      (w.Fits sign → a' = a) ∧
      d' = { w.d with signed := d'.signed, twin := d'.twin } ∧ (w.d.twin → d'.twin) ∧ b'.enrolled = w.b.enrolled ∧ b'.links = w.b.links ∧
      (d'.twin = false → ∃ l, b'.signed = l ++ l₀ ∧ (l.map fun e => e.2.drop (e.2.length - 64)).Nodup ∧
        ∀ e ∈ l, (e.2.drop (e.2.length - 64)).length = 64) :=
    ⟨a, w.d, w.b, g, fun _ => rfl, rfl, fun q => q, rfl, rfl, fun q => h.noted.log.imp fun _ k => ⟨k.1, k.2.nodup_iff.2 (h.noted.apart q), h.noted.length k.2⟩⟩
  unfold Member.attest
  dsimp only
  by_cases form : b.length ≠ 65 ∨ b.head? ≠ some 13
  · exact stay _ (by unfold attestT; simp only [if_pos form]; exact .pure _)
  have quiet (e : x.stated = none ∧ x.earlier = none) (hy : ∀ r, y.phase ≠ .running r) := stay (.error .outOfTurn) (by
    unfold attestT; simp only [if_neg form]; exact .pure _)
  have hp := h.phased; have hs := h.shaded.phase; have hn := h.noted.past
  unfold Phased at hp
  rw [if_neg form]
  rcases e : x.phase with _ | _ | _ | r <;> simp only [e] at hp hs hn
  · rw [if_pos (by simp [hp.2.2.2.2.1, hp.2.2.2.2.2.1])]; exact quiet ⟨hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩ (by simp [hs])
  · obtain ⟨_, -, q, -⟩ := hp
    rw [if_pos (by simp [q.2.2.2.2.2.1, q.2.2.2.2.2.2.1])]; exact quiet ⟨q.2.2.2.2.2.1, q.2.2.2.2.2.2.1⟩ (by simp [hs.1])
  · obtain ⟨_, _, -, q, -⟩ := hp
    rw [if_pos (by simp [q.2.2.2.2.2.1, q.2.2.2.2.2.2.1])]; exact quiet ⟨q.2.2.2.2.2.1, q.2.2.2.2.2.2.1⟩ (by simp [hs.1])
  obtain ⟨B, D, dealt, live⟩ := hp
  obtain ⟨-, -, u, hu, -, -, -, -, s₁, s₂, -, t₁, t₂, -⟩ := hs
  by_cases said : x.stated ≠ some b.tail ∧ x.earlier ≠ some b.tail
  · rw [if_pos said]
    exact stay _ (by unfold attestT; simp only [if_neg form, hu, s₁, s₂, if_pos said]; exact .pure _)
  rw [if_neg said]
  obtain ⟨a, ha, ea⟩ := live.said b.tail (by by_contra q; exact said (by simpa [not_or] using q))
  obtain ⟨text, e₁, e₂, e₃⟩ : ∃ text, (if u.stated = some b.tail then u.text else u.earlierText) = text ∧
      b.tail = (seen κ gt gp).digest 17 text ∧ text.length = 193 := by
    split_ifs with q
    · exact ⟨_, rfl, t₁ _ q⟩
    · exact ⟨_, rfl, t₂ _ (by rw [s₂]; by_contra k; exact said ⟨s₁ ▸ q, k⟩)⟩
  have hj := h.base.me.2
  have move : lawC gt z w.R (drive enc (mat E) su H E z.public (.attest y.n (digestOf b.tail)) w.s) w.b =
      .pure (({ sigs := fun _ => some (signWith z w.R w.b t.party (enc (.statement, a))) }, w.s),
        { w.b with signed := (t.party, enc (.statement, a)) :: w.b.signed }) := by
    simp only [drive, h.shaded.who.1, Gyre.Keyed.Typed.Move.proc, h.record.2, h.proc, dealt.batch, Option.elim_some, Gyre.Keyed.Typed.step,
      ea, digestOf_digestBytes, ha, if_true]
    rw [lawC, lawWith_map, ← lawC, lawC_sign hj, PMF.pure_map]
  refine ⟨.ok (14 :: signWith z w.R w.b t.party (enc (.statement, a))), { w.d with
      signed := (byte 17 :: text, (seen κ gt gp).digest 17 text) :: w.d.signed
      twin := w.d.twin || decide (∃ e ∈ w.d.signed, e.1 ≠ byte 17 :: text ∧ e.2 = (seen κ gt gp).digest 17 text) },
    { w.b with signed := (t.party, enc (.statement, a)) :: w.b.signed }, ?_, fun fit => ?_, rfl, fun q => ?_, rfl, rfl, fun q => ?_⟩
  · unfold attestT
    simp only [if_neg form, hu, s₁, s₂, if_neg said]
    rw [← s₁, e₁]
    refine (Gives.noteSig 17 text (by omega)).bind (Gives.moveThen move (.pure _))
  · rw [ea, show "gyre/statement" = useText .statement from rfl, sign_eq hid fit]; rfl
  · simp [q]
  · obtain ⟨l, k₁, k₂⟩ := h.noted.log
    refine ⟨(t.party, enc (.statement, a)) :: l, by rw [k₁]; rfl, ?_, fun e he => (List.mem_cons.1 he).elim
      (fun q => by rw [q, drop_enc]; exact List.length_ofFn) (h.noted.length k₂ e)⟩
    have := nodup_noted h.noted.apart (fun e he k => by
      have := (hn e he).2
      rw [k] at this
      simp only [List.head?_cons, Option.some.injEq] at this
      rcases this with q | q | ⟨q, -⟩ <;> exact absurd q (by decide)) q
    rw [List.map_cons, drop_enc, ← ea, e₂]
    exact (k₂.cons _).nodup_iff.2 this
end Gyre.Party.Bridge
