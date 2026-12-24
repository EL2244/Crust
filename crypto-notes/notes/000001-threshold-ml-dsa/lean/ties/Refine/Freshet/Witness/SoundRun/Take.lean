import Refine.Freshet.Witness.SoundRun.Join
/-! # Deal, Take and Check in the run -/
noncomputable section
namespace Refine.Freshet.Whole.Trio
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label first drawnVec used padBytes)
open Refine.Nilas.Code (value value_ok)
open Refine.RangeKeys (Wide)
open Refine.RangeKeys.Spec (Vals cut zeros pack packedLen numbers Expands)
open Refine.RangeKeys.Witness (zeros_len cut_zeros take_zeros drop_zeros zeros_add cut_past keyOfParty Nil nil_nil nil_zeros nil_ofFn nil_flatten
  Reach reach_pure reach_sample slice_of)
open Refine.Freshet.Prepare.Witness (one)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
open Refine.RangeKeys (get_set!)
open Refine.Freshet.Prepare.Witness (planBytes)
variable {l : Fin 4} {me : ℕ} {z : ℕ → Dealt} {out : ℕ → Deal}

def head (out : ℕ → Deal) (i : ℕ) : String × Bytes := ("freshet/header", zeros 64 ++ le 1 i ++ (out i).front.take g0.headerLen)
def countReq : Bytes := zeros 32 ++ [1, 2, 3]
/-- All strings that the parties hash for their decisions. -/
def strings (out : ℕ → Deal) : List (String × Bytes) := [head out 1, head out 2, head out 3, ("freshet/digests", zeros 64),
  ("freshet/deal", zeros 64 ++ countReq ++ (hd 1 ++ (hd 2 ++ hd 3))), ("freshet/plan", d0 ++ planBytes)]
theorem spread (out : ℕ → Deal) : Spread (strings out) := fun e he e' he' h => by
  refine List.inj_on_of_nodup_map (f := fun e : String × Bytes => (bytesG loud e.1 e.2 64).take 2) ?_ he he' (congrArg (List.take 2) h)
  simp only [strings, head, List.map_cons, List.map_nil, header_loud, digests_loud, deal_loud, plan_loud, at64]
  decide
/-- The dealings of the three honest parties. -/
def All (z : ℕ → Dealt) (out : ℕ → Deal) : Prop := ∀ i, Honest i → Made i (z i) (out i)
theorem front_fine (A : All z out) {i : ℕ} (h : Honest i) : frontStrings g0 (zeros 64) i (out i).front ⊆ strings out := by
  rw [frontStrings, (A i h).digests]
  rcases h with rfl | rfl | rfl <;> simp [strings, head]
theorem take0 (A : All z out) {x : Dealt} {S : List ℕ} (hm : Honest me) (h : Took me x S) {i : ℕ} (hi : i ∈ rest me) (hn : i ∉ S) :
    ∃ y, x.take loud g0 i (out i).front (out i).parcels[me - 1]! = .ok (0, y) ∧ Took me y (i :: S) := by
  obtain ⟨h1, h2⟩ := mem_rest.1 hi
  have M := A i h1
  obtain ⟨a, b, r, c, d⟩ := M.parcel me (mem_rest.2 ⟨hm, h2.symm⟩) x.seeds[i - 1]!
  rw [Dealt.take, h.session, on0]
  simp only [Bind.bind, Except.bind]
  rw [if_neg (not_not.2 (mem_parties.2 ⟨by omega, by rw [gn]; omega⟩)), h.keys, cut_zeros (by omega), h.lives _ (by omega),
    if_neg (by exact not_not.2 ⟨h.fresh _ (by omega) (by omega) (by rwa [Nat.sub_add_cancel (by omega)]), M.size, a, b, M.sealed⟩)]
  simp only [sess, c]
  have l1 := h.low; have l2 := h.digests; have l3 := h.headers; have l4 := h.heard; have l5 := h.verdicts
  refine ⟨_, rfl, rfl, rfl, h.lives, h.me', by simp [l1], by simp [l2], by simp [l3], by simp [l4], by simp [l5], h.rows,
    fun j hj c1 c2 => ?_, fun j hj => ?_, fun j hj => ?_⟩ <;> dsimp only
  · rw [List.mem_cons, not_or] at c2
    rw [get_set! _ _ _ _ (by omega), if_neg (by omega)]
    exact h.fresh j hj c1 c2.2
  · rw [get_set! _ _ _ _ (by omega), get_set! _ _ _ _ (by omega), get_set! _ _ _ _ (by omega)]
    by_cases e : j = i - 1
    · rw [if_pos e, if_pos e, if_pos e, headerDig_loud, show j + 1 = i by omega]
      exact ⟨d, M.digests, rfl⟩
    · rw [if_neg e, if_neg e, if_neg e]
      exact h.held j (hj.imp_right fun c => (List.mem_cons.1 c).resolve_left (by omega))
  · rw [get_set! _ _ _ _ (by omega)]
    split
    · rfl
    · exact h.heard' j ((List.mem_cons.1 hj).resolve_left (by omega))
/-- What the later steps need of the dealings that a party holds. -/
structure Kept (me : ℕ) (h : Held) : Prop where
  (me' : h.links.me = me) (rows : h.rows.length = 2) (heard : ∀ i < 3, i + 1 ≠ me → h.links.heard[i]! = true)
  (held : ∀ i < 3, h.low[i]!.length = 120 ∧ h.digests[i]! = zeros 64 ∧ h.headers[i]! = hd (i + 1))

variable [Lock] {grp : prepare.shape.Group} {s : State trio}
theorem honest {j : Fin 4} (h : j ∉ trio.C) : j ≠ 3 := fun e => h (Finset.mem_singleton.2 e)
/-- The notes of dealer i hold what it sent. -/
def Sent (out : ℕ → Deal) (i : ℕ) (t : Notes trio) : Prop := t.sid = zeros 64 ∧ ∀ m : Fin 4, m.val + 1 ∈ rest i →
  ∃ k ∈ t.links m, k.sid = zeros 64 ∧ k.front = (out i).front ∧ k.parcel = (out i).parcels[m.val]! ∧ k.secret = zeros 32
omit [Lock] in
theorem shown0 (hm : Honest me) {j : ℕ} (hj : j ∈ rest me) : cut (dealReq me) (g0.s.n + g0.shownJoinLen * (rest me).idxOf j) g0.shownJoinLen = zeros 5133 := by
  have := List.idxOf_lt_length_of_mem hj
  rw [rest_length hm] at this
  rw [dealReq, cut_past (k := g0.s.n) rfl, gj, cut_zeros (by omega)]
/-- The joins of the request clash with no join under the name zero. -/
theorem unmet0 (hm : Honest me) (N : ∀ j ≠ 3, (s.notes κ0 j).seeds ≠ [] → (s.notes κ0 j).sid = zeros 64) :
    Unmet g0 s.notes l (joined0 me) (dealReq me) := fun P hP j hj hm' κ => by
  rw [show trio.O = loud from rfl, admit0 hm] at hP; cases hP
  rw [Subsingleton.elim κ κ0, shownJoin, shown0 hm hm']
  refine fun c => ⟨fun d => d.1 ?_, fun d => d.1 (by rw [gn, cut_zeros (by omega)]; rfl)⟩
  rw [N j (honest hj) c, gn, take_zeros (by omega)]
  simp only [Notes.keys, show trio.O = loud from rfl, keyDig, bytes_mute "freshet/ek", ite_self, parties0, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, zeros_add]
  rfl
theorem deals (G : Given grp (strings out)) (A : All z out) (hl : l ≠ 3) (b : Base grp (strings out) s)
    (N : ∀ j ≠ 3, (s.notes κ0 j).sid = zeros 64) (hx : X s l = .joined (joined0 (l.val + 1))) : ∃ s', Leads s s' ∧ Base grp (strings out) s' ∧
      (X s' l = .dealt (z (l.val + 1)) ∧ Sent out (l.val + 1) (s'.notes κ0 l)) ∧ Aside l s s' := by
  have hm := among hl
  have M := A _ hm
  obtain ⟨req, hv⟩ := slice_of G.wide (dealReq (l.val + 1)) (by rw [dealReq, List.length_append, zeros_len]; simp [flags])
  obtain ⟨s', a1, a2, a3, a4, a5, -⟩ := advance G b hl (c := .deal req) trivial nofun nofun hx nofun nofun (y := .dealt (z (l.val + 1)))
    (r := some (.ok ((out (l.val + 1)).front :: (out (l.val + 1)).back :: (out (l.val + 1)).parcels, none)))
    (by simp only [step, hv, M.deal, next])
    ⟨hv ▸ unmet0 hm fun j hj _ => N j hj, fun P hP j hj hm' => by
      rw [hv, show trio.O = loud from rfl, admit0 hm] at hP; cases hP
      rw [hv, shownJoin, shown0 hm hm', gn, cut_zeros (by omega)]
      exact ⟨N j (honest hj), rfl⟩⟩
    (by
      simp only [noteAfter, Notes.after, replyOf, Option.bind_some, Except.toOption, Option.map_some, Option.getD_some,
        List.getElem!_cons_zero, N l hl, List.append_subset]
      exact ⟨front_fine A hm, b.fine l⟩)
    (fun m k hk => by cases hk; exact ⟨rfl, rfl⟩)
  refine ⟨s', a1, a2, ⟨a3, a4 ▸ N l hl, fun m hm' => ?_⟩, a5⟩
  rw [a4]
  refine ⟨_, rfl, N l hl, rfl, rfl, ?_⟩
  have := m.isLt
  simp only [secretsOf, hv, show trio.O = loud from rfl, admit0 hm, Bind.bind, Except.bind,
    show List.ofFn R0.coins = zeros 160 from List.ofFn_const _ 0, seal0, Except.toOption, Option.map_some, Option.getD_some, keysFor]
  rw [show m.val = m.val + 1 - 1 from rfl, Spec.Setting.parties, Refine.RangeKeys.upto_get _ (by omega) (by rw [gn]; omega), if_pos hm']
theorem takes (G : Given grp (strings out)) (A : All z out) (hl : l ≠ 3) (b : Base grp (strings out) s)
    (N : ∀ j : Fin 4, j ≠ 3 → Sent out (j.val + 1) (s.notes κ0 j)) {x S} (hx : X s l = .dealt x) (h : Took (l.val + 1) x S) {i : ℕ}
    (hi : i ∈ rest (l.val + 1)) (hn : i ∉ S) : ∃ s' y, Leads s s' ∧ Base grp (strings out) s' ∧ X s' l = .dealt y ∧ Took (l.val + 1) y (i :: S) ∧
      Sent out (l.val + 1) (s'.notes κ0 l) ∧ Aside l s s' := by
  have hm := among hl
  obtain ⟨h1, h2⟩ := mem_rest.1 hi
  obtain ⟨y, e, t⟩ := take0 A hm h hi hn
  have wide : one.high g0 = 1546 := by rw [Shape.high, olots]; rfl
  obtain ⟨front, hf⟩ := slice_of G.wide (out i).front (by
    rw [(A i h1).size, Shape.frontLen, Prepare.Witness.ol, show g0.headerLen = 755 from Prepare.Witness.gh (ρ := 0)]; norm_num)
  obtain ⟨pc, hp⟩ := slice_of G.wide (out i).parcels[l.val]! (by
    have := ((A i h1).parcel _ (mem_rest.2 ⟨hm, h2.symm⟩) []).1
    rw [Nat.add_sub_cancel, Shape.parcelLen, olow, wide, packedLen] at this
    rw [this]; split <;> norm_num)
  have v : (⟨.ofNat _ i⟩ : Usize).val = i := small_val (by omega)
  generalize (⟨.ofNat _ i⟩ : Usize) = u at v
  have na : let t := noteAfter s l (.dealt x) (.take u front pc) (.dealt y) (some (.ok ([le 1 0], none)))
      t.links = (s.notes κ0 l).links ∧ t.sid = (s.notes κ0 l).sid ∧ t.hashed ⊆ strings out := by
    simp only [noteAfter, Notes.after]
    split
    · split
      · exact ⟨rfl, rfl, List.append_subset.2 ⟨by rw [(N l hl).1, v, hf]; exact front_fine A h1, b.fine l⟩⟩
      · exact ⟨rfl, rfl, b.fine l⟩
    · exact ⟨rfl, rfl, b.fine l⟩
  obtain ⟨s', a1, a2, a3, a4, a5, -⟩ := advance G b hl (c := .take u front pc) trivial nofun nofun hx nofun nofun (y := .dealt y)
    (r := some (.ok ([le 1 0], none))) (by simp only [step, v, hf, hp, show (out i).parcels[l.val]! = (out i).parcels[l.val + 1 - 1]! from rfl, e, next])
    (fun j hj ej _ _ _ _ => by
      obtain rfl : i = j.val + 1 := v.symm.trans ej
      obtain ⟨k, k0, k1, k2, k3, k4⟩ := (N j (honest hj)).2 l (mem_rest.2 ⟨hm, h2.symm⟩)
      exact ⟨k, k0, by rw [k1, h.session]; rfl, by rw [k2, hf], by rw [k3, hp], k4.symm⟩)
    na.2.2 (fun m k hk => b.still l m k (na.1 ▸ hk))
  exact ⟨s', y, a1, a2, a3, t, by rw [Sent, a4, na.1, na.2.1]; exact N l hl, a5⟩
theorem checks (G : Given grp (strings out)) (A : All z out) (hl : l ≠ 3) (b : Base grp (strings out) s)
    (N : ∀ j : Fin 4, j ≠ 3 → Sent out (j.val + 1) (s.notes κ0 j)) (hx : X s l = .dealt (z (l.val + 1))) :
    ∃ s', Leads s s' ∧ Base grp (strings out) s' ∧ ((∃ h, X s' l = .checked ⟨sess (l.val + 1), h⟩ ∧ Kept (l.val + 1) h) ∧
      Sent out (l.val + 1) (s'.notes κ0 l)) ∧ Aside l s s' := by
  have hm := among hl
  obtain ⟨i, j, e, ne⟩ : ∃ i j, rest (l.val + 1) = [i, j] ∧ j ≠ i := by rcases three hl with rfl | rfl | rfl <;> exact ⟨_, _, rfl, by decide⟩
  have keep {s s' : State trio} (N : ∀ j : Fin 4, j ≠ 3 → Sent out (j.val + 1) (s.notes κ0 j)) (a : Aside l s s')
      (h : Sent out (l.val + 1) (s'.notes κ0 l)) (j : Fin 4) (hj : j ≠ 3) : Sent out (j.val + 1) (s'.notes κ0 j) := by
    by_cases c : j = l
    · rwa [c]
    · rw [(a.1 j c).2]; exact N j hj
  obtain ⟨s₁, y₁, a1, a2, a3, a4, a5, a6⟩ := takes G A hl b N hx (A _ hm).took (i := i) (by simp [e]) nofun
  obtain ⟨s₂, y, b1, b2, b3, t, b5, b6⟩ := takes G A hl a2 (keep N a6 a5) a3 a4 (i := j) (by simp [e]) (by simpa using ne)
  obtain ⟨s', c1, c2, c3, c4, c5, -⟩ := advance G b2 hl (c := .check) trivial nofun nofun b3 nofun nofun (y := .checked y.check.1)
    (r := some (.ok ([y.check.2], none))) rfl trivial (b2.fine l) (b2.still l)
  have mem : ∀ k < 3, k + 1 ≠ l.val + 1 → k + 1 ∈ [j, i] := fun k hk c => by
    have := mem_rest.2 ⟨show Honest (k + 1) by omega, c⟩
    rw [e] at this; simpa [or_comm] using this
  exact ⟨s', a1.trans (b1.trans c1), c2, ⟨⟨y.held, by rw [c3, ← t.session]; rfl, t.me', t.rows, fun k hk c => t.heard' k (mem k hk c),
    fun k hk => t.held k (or_iff_not_imp_left.2 (mem k hk))⟩, c4 ▸ b5⟩, a6.trans (b6.trans c5)⟩

end Refine.Freshet.Whole.Trio
