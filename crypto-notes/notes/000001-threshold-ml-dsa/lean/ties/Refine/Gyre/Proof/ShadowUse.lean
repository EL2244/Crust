import Refine.Gyre.Proof.ShadowSet
/-! # The program after the lock, as the coordinator follows it -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre _root_.Gyre.Circuit _root_.Gyre.Engine

abbrev Words := alloc.vec.Vec U32
/-- The attempts with the opened values ds run the program P on the message m, or wait for one. -/
def Rest (form : circuit.Form) (y : Party.Task) (ds : List Words) (m : Option Bytes) (P : Plan Fq) : Prop := ∃ s ∈ y.sharing, ∃ ms n,
  List.Forall₂ (fun (dv : Words) a => Holds dv.val ((suite form).pub a)) ds ms ∧ 2 * ms.length ≤ n + m.toList.length ∧
  P = spend (suite form) H (.of (s.rho, E s.rho) s.t) s.t 0 (y.atOnce - 1) n m ms
def MuOf (y : Party.Task) (mu : Array U8 64#usize) (m : Bytes) : Prop :=
  ∃ s ∈ y.sharing, bytes mu.val = take 64 (H (take 64 (H (PK.of (s.rho, E s.rho) s.t).encode) ++ m))
/-- A follows the set if an attempt of it is accepted, and B if none is. -/
def Beyond (form : circuit.Form) (y : Party.Task) (mu : Array U8 64#usize) (ds : List Words) (A B : Plan Fq) : Prop :=
  Rest form y ds none A ∧ ∃ m, MuOf y mu m ∧ Rest form y ds (some m) B
/-- The program has j joint rounds to come on circuits that meet R, and so do the circuits that the coordinator keeps, with W. -/
def Joint {γ : Type} (xs : List γ) (R : γ → Attempt → Prop) (W : γ → Vec 6 (ZMod 16) → Prop) (j : ℕ) (A B P : Plan Fq) (set : Followed) : Prop :=
  (∃ cs note, P = byShows (settleOn A B) (together false j cs) note ∧ List.Forall₂ R xs cs) ∧
  List.Forall₂ (fun a (z : Attempt × Vec 6 (ZMod 16)) => R a z.1 ∧ W a z.2) xs set
/-- The high bits before the digits open. -/
def Before308 (dv : Words) (w : Vec 6 (ZMod 16)) : Prop :=
  ∃ D : List Fq, Holds dv.val D ∧ D.length = 1536 ∧ w = fun j : Fin (6 * 256) => -((D.getD j 0).val : ZMod 16)
/-- The public parts of a new set. -/
def newSet (y : Party.Task) (note : Note) : Followed := y.sharing.elim [] fun s => note.map fun (d, m) =>
  let mu := take 64 (H (take 64 (H (PK.of (s.rho, E s.rho) s.t).encode) ++ m))
  (if y.wide then Band.Engine.atLeast 3 (Band.Circuit.finish H (E s.rho) s.t 0 ⟨0, 0, 0, 0, 0, (d.getD · 0)⟩ mu)
    else Circuit.finish H (E s.rho) s.t 0 ⟨0, 0, 0, 0, (d.getD · 0)⟩ mu, fun j => -((d.getD j 0).val : ZMod 16))
theorem enter_new {c : Party.Lead} (h : c.locked = true) {v note k} (hn : note ≠ []) :
    c.enter H E (.show v note k) = { c with plan := .show v note k, shown := 1, set := newSet c.task note } := by
  simp only [Party.Lead.enter, h, not_true, if_false, hn]; rfl
theorem enter_next {c : Party.Lead} (h : c.locked = true) {v k} :
    c.enter H E (.show v [] k) = { c with plan := .show v [] k, shown := c.shown + 1 } := by
  simp only [Party.Lead.enter, h, not_true, if_false, if_true]
theorem Rest.nil {form y m P} (h : Rest form y [] m P) : P = .stop := by
  obtain ⟨s, -, ms, n, h, -, rfl⟩ := h
  cases h; exact spend_nil ..
theorem Rest.ask {form y ds P} (h : Rest form y ds none P) (hne : ds ≠ []) : ∃ k, P = .ask k ∧ ∀ m, ∃ Q, k m = .echo Q ∧ Rest form y ds (some m) Q := by
  obtain ⟨s, hs, ms, n, h, hn, rfl⟩ := h
  have : ms ≠ [] := fun e => hne (List.length_eq_zero_iff.1 (h.length_eq.trans (by rw [e]; rfl)))
  have := List.length_pos_iff.2 this
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
  exact ⟨_, spend_ask _ _ _ _ _ _ ‹_›, fun m => ⟨_, rfl, s, hs, ms, n, h, by simpa using hn, rfl⟩⟩
theorem pub_length {form} (a : (suite form).Ready Fq) : ((suite form).pub a).length = 1536 := by
  cases form
  exacts [pub_short a ▸ List.length_ofFn, pub_wide a ▸ List.length_ofFn]
theorem ofFn_getD {D : List Fq} (h : D.length = 1536) : List.ofFn (fun j : Fin (6 * 256) => D.getD j 0) = D :=
  List.ext_getElem (by rw [List.length_ofFn, h]) fun i _ h2 => by rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h2]
/-- A set begins. -/
theorem Rest.begin {form y ds m P} (h : Rest form y ds (some m) P) (hne : ds ≠ []) (h1 : 1 ≤ y.atOnce) (hw : y.wide = true ↔ form = .Wide)
    {mu} (hm : MuOf y mu m) {s' : gyre.task.Sharing} (hs' : ∀ s ∈ y.sharing, SharingIs s' s) :
    ∃ v note k A B, P = .show v note k ∧ note ≠ [] ∧ Beyond form y mu (ds.drop y.atOnce) A B ∧
      Joint (ds.take y.atOnce) (Begun form s'.key mu) Before308 (suite form).joint A B P (newSet y note) := by
  obtain ⟨s, hs, ms, n, hp, hn, rfl⟩ := h
  obtain ⟨s₀, hs₀, hm'⟩ := id hm
  obtain rfl : s₀ = s := Option.mem_unique hs₀ hs
  have hk := (hs' _ hs).1
  have hne' : ms ≠ [] := fun e => hne (List.length_eq_zero_iff.1 (hp.length_eq.trans (by rw [e]; rfl)))
  have := List.length_pos_iff.2 hne'
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
  have ew : y.atOnce - 1 + 1 = y.atOnce := by omega
  have ht := List.forall₂_take y.atOnce hp
  have hcs : List.Forall₂ (Begun form s'.key mu) (ds.take y.atOnce)
      ((ms.take y.atOnce).map ((suite form).finish H (E s₀.rho) s₀.t 0 · (bytes mu.val))) :=
    List.forall₂_map_right_iff.2 (ht.imp fun _ _ h => begun hk form 0 _ h mu)
  have hne'' : ds.take y.atOnce ≠ [] := by
    have := List.length_pos_iff.2 hne
    rw [← List.length_pos_iff, List.length_take]; omega
  obtain ⟨v, -, hv⟩ := (asked_round (n := fun _ => 308) hcs).1 hne''
  obtain ⟨j, hj⟩ : ∃ j, (suite form).joint = j + 1 := by cases form; exacts [⟨1, rfl⟩, ⟨2, rfl⟩]
  have hd := List.forall₂_drop y.atOnce hp
  have hl : 2 * (ms.drop y.atOnce).length ≤ n := by simp at hn ⊢; omega
  rw [spend_set _ _ _ _ _ _ m hne', ew, ← hm']
  refine ⟨v, _, _, _, _, by rw [hj]; exact hv _ _ _, by simpa using ⟨by omega, hne'⟩,
    ⟨⟨s₀, hs, _, n, hd, hl, rfl⟩, m, hm, s₀, hs, _, n, hd, by omega, rfl⟩, ⟨_, _, rfl, hcs⟩, ?_⟩
  rw [newSet, show y.sharing = some s₀ from hs, Option.elim_some, List.map_map]
  refine List.forall₂_map_right_iff.2 (ht.imp fun dv a h => ⟨?_, _, h, pub_length a, rfl⟩)
  have e := ofFn_getD (pub_length a)
  dsimp only [Function.comp]
  rw [← hm']
  cases form
  · rw [if_neg fun c => nomatch hw.1 c]
    exact begun hk .Short 0 ⟨0, 0, 0, 0, _⟩ (by rw [pub_short]; dsimp only; rw [e]; exact h) mu
  · rw [if_pos (hw.2 rfl)]
    exact begun hk .Wide 0 ⟨0, 0, 0, 0, 0, _⟩ (by rw [pub_wide]; dsimp only; rw [e]; exact h) mu
theorem forall₂_get {α β : Type} {P : α → β → Prop} {l : List α} {m : List β} (e : l.length = m.length)
    (h : ∀ (i : ℕ) a, l[i]? = some a → ∃ c, m[i]? = some c ∧ P a c) : List.Forall₂ P l m :=
  List.forall₂_iff_get.2 ⟨e, fun i h1 h2 => by
    obtain ⟨c, hc, hp⟩ := h i _ (List.getElem?_eq_getElem h1)
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hc
    exact hp⟩
/-- One joint round: the program shows the values of all attempts, and each attempt of the program and of the kept set reads its stretch. -/
theorem Joint.round {γ : Type} {xs : List γ} {n : γ → ℕ} {Q : γ → Slice U32 → Attempt → Prop} {W j A B P set}
    (h : Joint xs (fun a c => Asked c (n a) (Q a)) W (j + 1) A B P set) (hne : xs ≠ []) :
    ∃ v note, ∃ next : List Fq → List Attempt, P = .show v note (fun u => byShows (settleOn A B) (together false j (next u))) ∧
      v.length = (xs.map n).sum ∧ set.length = xs.length ∧ ∀ u : List Fq, u.length = (xs.map n).sum → (next u).length = xs.length ∧
        ∀ b, (Party.Lead.feed b set u).length = xs.length ∧ ∀ i a, xs[i]? = some a → ((xs.take i).map n).sum + n a ≤ u.length ∧
          ∃ c z w, (next u)[i]? = some c ∧ (Party.Lead.feed b set u)[i]? = some z ∧ W a w ∧
            z.2 = (if b then fun j : Fin (6 * 256) => w j + (unpack 5 16 ((u.drop ((xs.take i).map n).sum).getD · 0) j : ℕ) + 1 else w) ∧
            ∀ o : Slice U32, Holds o.val ((u.drop ((xs.take i).map n).sum).take (n a)) → Q a o c ∧ Q a o z.1 := by
  obtain ⟨⟨cs, note, rfl, h1⟩, h2⟩ := h
  have h3 : List.Forall₂ (fun a c => Asked c (n a) (Q a)) xs (set.map (·.1)) := List.forall₂_map_right_iff.2 (h2.imp fun _ _ h => h.1)
  obtain ⟨v, hv, e⟩ := (asked_round h1).1 hne
  refine ⟨v, note, fed cs, e _ _ _, hv, h2.length_eq.symm, fun u hu => ⟨((asked_round h1).2 u hu).1, fun b => ?_⟩⟩
  obtain ⟨l3, r3⟩ := (asked_round h3).2 u hu
  rw [← feed_fst b, List.length_map] at l3
  refine ⟨l3, fun i a ha => ?_⟩
  obtain ⟨le, -, c, hc, hq⟩ := ((asked_round h1).2 u hu).2 i a ha
  obtain ⟨-, pre, c', hc', hq'⟩ := r3 i a ha
  rw [← feed_fst b, List.getElem?_map, Option.map_eq_some_iff] at hc'
  obtain ⟨z, hz, rfl⟩ := hc'
  obtain ⟨⟨_, w⟩, hw, ⟨_, _, rfl, -⟩, hW⟩ := forall₂_at h2.flip ha
  refine ⟨le, c, z, w, hc, hz, hW, ?_, fun o ho => ⟨hq o ho, hq' o ho⟩⟩
  cases b
  · have := congrArg (·[i]?) (feed_snd set u)
    simpa [hz, hw] using this
  · have := feed_first set u hw
    rw [List.getElem?_map, hz, pre] at this
    exact Option.some.inj this
/-- The first attempt that passes tells its mask. -/
def Settles (key : finish.Key) (ch : finish.Challenge) (sig : Slice U32 → Result (Option (alloc.vec.Vec U8))) (n : ℕ) (set : Followed) : Prop :=
  ∃ r f w, set.find? Party.Lead.running = some (.ask r f, w) ∧ High ch w ∧
    ∀ (o : Slice U32) u, Holds o.val u → u.length = n → ∃ σ, f u = .ret (some σ) ∧ sig o ⦃ Signed key ch σ ⦄
theorem settles {key} {ch : ℕ → finish.Challenge} {sig : ℕ → Slice U32 → Result (Option (alloc.vec.Vec U8))} {n : ℕ} (A B : Plan Fq) {cs : List Attempt} {set : Followed} {j : ℕ}
    (h : FirstOf (fun i b => ∃ c z, cs[i]? = some c ∧ set[i]? = some z ∧ High (ch i) z.2 ∧ Passed key (ch i) (sig i) n c b ∧
      Passed key (ch i) (sig i) n z.1 b) cs.length j) :
    if j < cs.length then (∃ v, settleOn A B cs = .tell v A ∧ v.length = n) ∧ Settles key (ch j) (sig j) n set else settleOn A B cs = B := by
  have low : ∀ i < j, cs[i]? = some (.ret none) := fun i hi => let ⟨_, _, e, _, _, hc, _⟩ := h.2.1 i hi; (show _ = _ from hc) ▸ e
  split
  · obtain ⟨_, ⟨_, w⟩, e, e', hw, ⟨v, k, rfl, hv, -⟩, v', k', rfl, -, hk⟩ := h.2.2 ‹_›
    refine ⟨⟨v, settle_some A B low e, hv⟩, _, k', w, find_running (fun i hi => ?_) e', hw, hk⟩
    obtain ⟨_, z, -, e, -, -, hz⟩ := h.2.1 i hi
    rw [List.getElem?_map, e, Option.map_some, show z.1 = _ from hz]
  · exact settle_none A B fun i hi => low i (by omega)
end Refine.Gyre
