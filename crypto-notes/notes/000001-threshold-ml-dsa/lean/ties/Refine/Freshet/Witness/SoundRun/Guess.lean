import Refine.Freshet.Witness.SoundRun.Voters
/-! # A control: a guess of a dealer's seed -/
noncomputable section
namespace Refine.Freshet.Whole.Trio
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.RangeKeys.Spec (cut zeros)
open Refine.RangeKeys.Witness (nil_nil reach_pure)
open _root_.RangeKeys (leaves_map leaves_serve_inv)
variable [Lock]

theorem secret_le {Y : Setting} (ok : Y.Ok) (g : Group) (x req) (R : Fresh Y) (m) : (secretsOf g x req R m).length ≤ 32 := by
  unfold secretsOf
  cases e : x.admit Y.O g req >>= fun P => sealAll Y.O g P (req.drop g.s.n) (.ofFn R.coins) with
  | error _ => exact Nat.zero_le _
  | ok keys =>
    obtain ⟨P, -, e⟩ := Refine.RangeKeys.Bridge.bind_ok e
    unfold sealAll at e
    dsimp only at e
    split at e <;> cases e
    show List.length (List.map _ _ : List Bytes)[m.val]! ≤ 32
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_map]
    cases g.s.parties[m.val]? with
    | none => exact Nat.zero_le _
    | some i =>
      show List.length (if _ then _ else _) ≤ 32
      split
      · generalize hy : Y.O.encaps _ _ = y
        cases y with
        | none => exact Nat.zero_le _
        | some y => exact (ok.lengths.encaps _ _ y hy).2.le
      · exact List.length_take_le ..
/-- Names have 64 bytes or none, links come with a seed, no secret of a link has 64 bytes, and nothing is found without a guess. -/
def Lengths {Y : Setting} (s : State Y) : Prop := (∀ κ i, ((s.notes κ i).sid.length = 0 ∨ (s.notes κ i).sid.length = 64) ∧
  ∀ m, ((s.notes κ i).links m).isSome → (s.notes κ i).seed.isSome) ∧ (∀ y ∈ s.secrets, y.length ≠ 64) ∧ (s.found → s.tried ≠ [])
theorem lengths_host {Y : Setting} (ok : Y.Ok) (T a k) (y : Move Y) (s : State Y) (h : Lengths s) : Leaves (fun r => Lengths r.2) (host T a k y s) := by
  cases y with
  | point z => exact h
  | parcel κ i l pc => exact h
  | enrol keys =>
    show Lengths _
    split
    · split <;> exact h
    · exact h
  | sign i b => rw [host]; split; exacts [leaves_map _ fun _ => h, h]
  | guess x => exact ⟨h.1, h.2.1, fun _ => nofun⟩
  | ask κ l c =>
    refine Hid.host_ask (fun _ _ => h) fun g R p' r said _ => ?_
    intro p
    have own : let n := Frame.noted g T a s κ l c R p.read p'.read r; (n.sid.length = 0 ∨ n.sid.length = 64) ∧ ∀ m, (n.links m).isSome → n.seed.isSome := by
      unfold Frame.noted Notes.after
      split
      · rename_i z _ _ e _
        cases p' <;> cases e
        exact ⟨.inr ((bytes_length _).trans (by simp)), (h.1 κ l).2⟩
      · exact ⟨(h.1 κ l).1, fun _ _ => rfl⟩
      · split
        · split <;> exact h.1 κ l
        · exact h.1 κ l
      all_goals exact h.1 κ l
    have notes (κ' i) : let n := (Frame.moved g T a s κ l c R p p' r).notes κ' i
        (n.sid.length = 0 ∨ n.sid.length = 64) ∧ ∀ m, (n.links m).isSome → n.seed.isSome := by
      by_cases e : (κ', i) = (κ, l)
      · cases e; simpa only [Frame.moved, update_self] using own
      · simpa only [Frame.moved, Frame.update_away _ _ e] using h.1 κ' i
    unfold Frame.closed; dsimp only
    split <;> try exact ⟨notes, h.2⟩
    rename_i e e' _
    have len := secret_le ok g
    refine ⟨notes, fun y hy => (List.mem_append.1 hy).elim (fun hy => ?_) (h.2.1 y), fun c => c.elim h.2.2 fun ⟨_, c, _⟩ => List.ne_nil_of_mem c⟩
    obtain ⟨m, -, hy⟩ := List.mem_flatMap.1 hy
    have := (h.1 κ l).1
    rw [Frame.noted, e, e'] at hy
    simp only [Notes.after, Option.map_some, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> simp only [link, sieve, pair, List.length_append, le, List.length_map, List.length_range, Sharing.bytesG_length]
    · generalize hz : secretsOf _ _ _ _ _ = z
      have : z.length ≤ 32 := hz ▸ len ..
      omega
    all_goals omega
theorem guessWins : GuessWins := fun hw => by
  obtain ⟨keys, grp, hg, en⟩ := enrols hw
  obtain ⟨z, out, A⟩ : ∃ z out, All z out := by
    have : ∀ i : ℕ, ∃ w : Dealt × Deal, Honest i → Made i w.1 w.2 := fun i => by
      obtain ⟨z, out, -⟩ := deals0 (.inl rfl)
      by_cases c : Honest i
      · obtain ⟨z, out, m⟩ := deals0 c
        exact ⟨(z, out), fun _ => m⟩
      · exact ⟨(z, out), fun h => absurd h c⟩
    choose w hw using this
    exact ⟨_, _, hw⟩
  have G : Given grp (strings out) := ⟨hw, hg, spread out⟩
  have l0 : Leads .start { State.start with group := some grp } := .one (x := .enrol keys) (en ▸ reach_pure _)
  obtain ⟨_, l1, h⟩ := round (A := fun _ x _ => x = .idle) (B := fun l x t => x = .joined (joined0 (l.val + 1)) ∧ t.sid = zeros 64) (G := fun _ _ => True)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun s l hl b _ hx => joins G hl b hx) (s := { State.start with group := some grp })
    ⟨⟨rfl, trivial, id, fun _ => trivial, fun _ => List.nil_subset _, fun _ _ => nofun, fun _ _ => nil_nil, fun _ _ => nil_nil, nofun, rfl, id⟩, fun _ _ => rfl⟩
  obtain ⟨s, l2, b, h⟩ := round (A := fun l x t => x = .joined (joined0 (l.val + 1)) ∧ t.sid = zeros 64)
    (B := fun l x t => x = .dealt (z (l.val + 1)) ∧ Sent out (l.val + 1) t) (G := fun _ t => t.sid = zeros 64)
    (fun _ _ _ h => h.2) (fun _ _ _ h => h.2.1) (fun s l hl b N hx => deals G A hl b N hx.1) h
  have all := l0.trans (l1.trans l2)
  have mk := unmarked all (silent all fun l hl _ _ c => nomatch (h l hl).1.symm.trans c).1 b.tried
  obtain ⟨xs, go⟩ := all
  have run := (go [] ((), s) (reach_pure _)).fixed
  have inv : Lengths s := Keyed.fixed_leaves _ (leaves_serve_inv (lengths_host (trio_ok hw) T0 a0 k0) _
    ⟨fun _ _ => ⟨.inl rfl, fun _ c => by cases c⟩, fun _ c => (List.not_mem_nil c).elim, False.elim⟩) _ run
  have seeds (i : Fin 4) (hi : i ≠ 3) : (s.notes κ0 i).seed.isSome := by
    obtain ⟨m, hm⟩ : ∃ m : Fin 4, m.val + 1 ∈ rest (i.val + 1) := by revert i; decide
    obtain ⟨e, he, -⟩ := (h i hi).2.2 m hm
    exact (inv.1 κ0 i).2 m (Option.isSome_of_mem he)
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (seeds 0 (by decide))
  have hid : Hidden s.notes s.shown (.ofFn d) := ⟨κ0, 0, .inl ⟨d, hd, rfl⟩⟩
  rw [List.append_nil] at run
  exact ⟨trio, T0, a0, k0, xs, .ofFn d, s, _, trio_ok hw, k0_drawn, run, fun i hi => ⟨κ0, Option.isSome_iff_ne_none.1 (seeds i (honest hi))⟩, b.tried,
    fun c => inv.2.2 c b.tried, hid, rfl, ⟨b.sound, fun c => inv.2.1 _ c List.length_ofFn⟩, b.whole,
    mk.1, mk.2.1, b.fair, .inr hid,
    fun _ => .inl (.inr (.inr (.inr (.inl (.inr hid)))))⟩

end Refine.Freshet.Whole.Trio
