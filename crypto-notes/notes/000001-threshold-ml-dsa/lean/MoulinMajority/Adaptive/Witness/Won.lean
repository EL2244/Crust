import Moulin.Proof.Gauss.Top.Wit
import MoulinMajority.Adaptive.Witness.Three
import MoulinMajority.Adaptive.Witness.WonPath
import MoulinMajority.Witness.Runs.LiarsChance
import MoulinMajority.Witness.Runs.MoreSigAll
/-! # The game with falls can be won within the counts -/
noncomputable section
namespace MoulinMajority.Adaptive.Witness.Won
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk)
variable {G : Setup} {α β : Type}

theorem script_calls (c : Act G → Bool) (o : α) : ∀ (xs : List (Act G)) (n : ℕ), xs.length ≤ n → Law.Calls c (script o xs) n
  | [], _, _ => trivial
  | x :: xs, n, h => by
    have := Bool.toNat_le (c x)
    rw [List.length_cons] at h
    exact ⟨by omega, fun _ => script_calls c o xs _ (by omega)⟩
theorem script_walk {g : Correct.Tables} (o : α) {z z' : Stand G} {xs} (h : Path g z xs z') : Walk g ((script o xs).serve Stand.answer z) (o, z') := by
  induction h with
  | nil => exact .ret _
  | cons x z r y xs _ hx _ ih => exact (MoulinMajority.Witness.walk_of_mem_fixed g _ hx).bind ih
theorem script_falls (o : α) : ∀ (l : List (Party G)) (z : Stand G), (z.falls ++ l).Nodup → G.Bears (z.falls ++ l).toFinset →
    (script o (l.map Act.fall)).serve Stand.answer z = pure (o, afterAll z l)
  | [], _, _, _ => rfl
  | j :: l, z, hn, hb => by
    show (Stand.answer (.fall j) z).bind _ = _
    rw [answer_fall (z := z) (may_of (l₁ := []) hn hb rfl)]
    exact script_falls o l (z.without j) (by simpa [Stand.without] using hn) (by simpa [Stand.without] using hb)
theorem leaves_map {Q : Type} {R : Q → Type} {P : β → Prop} (f : α → β) (h : ∀ a, P (f a)) : ∀ p : Prog Q R α, Leaves P (f <$> p)
  | .ret a => h a
  | .draw _ k => fun b => leaves_map f h (k b)
  | .ask _ k => fun b => leaves_map f h (k b)
theorem leaves_bind {Q : Type} {R : Q → Type} {P : α → Prop} {P' : β → Prop} {f : α → Prog Q R β} (h : ∀ a, P a → Leaves P' (f a)) :
    ∀ p : Prog Q R α, Leaves P p → Leaves P' (p.bind f)
  | .ret a, l => h a l
  | .draw _ k, l => fun b => leaves_bind h (k b) (l b)
  | .ask _ k, l => fun b => leaves_bind h (k b) (l b)
theorem move_falls (x : Move G) (z : Stand G) : Leaves (fun r => r.2.falls = z.falls) (z.answer (.move x)) := by
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _) <;> simp only [Stand.answer, Stand.move] <;> apply leaves_map <;> intro _ <;> rfl
theorem script_moves (o : α) {P} (xs : List (Act G)) (h : ∀ z : Stand G, z.falls = [] → Leaves P ((script o xs).serve Stand.answer z)) :
    ∀ (ys : List (Move G)) (z : Stand G), z.falls = [] → Leaves P ((script o (ys.map .move ++ xs)).serve Stand.answer z)
  | [], z, e => h z e
  | y :: ys, z, e => leaves_bind (fun r hr => script_moves o xs h ys r.2 (hr.trans e)) _ (move_falls y z)
theorem leaves_mono {Q : Type} {R : Q → Type} {P P' : α → Prop} (h : ∀ a, P a → P' a) : ∀ p : Prog Q R α, Leaves P p → Leaves P' p
  | .ret a, l => h a l
  | .draw _ k, l => fun b => leaves_mono h (k b) (l b)
  | .ask _ k, l => fun b => leaves_mono h (k b) (l b)

theorem large_members (ρ : ℕ) : large.members ρ = if ρ = 0 then univ else ∅ := by
  split_ifs with h
  · exact filter_true_of_mem fun _ _ => h.symm
  · exact filter_false_of_mem fun _ _ e => h e.symm
theorem large_f (ρ : ℕ) : large.f ρ = 63 := show (128 - 1) / 2 = 63 by norm_num
theorem large_ok (C : Finset (Party large)) (h : #C ≤ 63) : (large.static C).Ok := by
  refine ⟨fun j => ⟨Nat.succ_pos _, j.2⟩, fun ρ => ⟨fun a _ b _ h => Nat.succ_lt_succ h, (card_le_card inter_subset_right).trans (h.trans (large_f ρ).ge), ?_⟩⟩
  have e : (large.static C).members ρ = if ρ = 0 then univ else ∅ := large_members ρ
  rw [e]; split_ifs
  · exact .inr ⟨show 3 ≤ 128 by decide, (card_fin 128).ge, rfl⟩
  · exact .inl rfl
theorem large_no_reshare (S key ρ) : ¬ (Task.reshare S key ρ : Task large).Ok := fun ⟨a, ⟨i, hi⟩, _, b, _, c⟩ => by
  have ha := a hi
  rw [large_members] at ha c
  split_ifs at ha with u
  · rw [if_neg fun v => b (v.trans u.symm)] at c; exact not_nonempty_empty c
  · exact notMem_empty _ ha

theorem any_hints (k : PK) (m : Bytes) (h : Vec 6 Bool) : Hop.eval Chain.table (verify MoulinMajority.hash k m ⟨take 48 Chain.full, 0, h⟩) := by
  simp only [verify, recompute, digest, MoulinMajority.hash, eval_bind, eval_pure, eval_call, Chain.table_h]
  exact ⟨lt_of_le_of_lt (Finset.sup_le fun i _ => by simp [centred] : _ ≤ 1) (by norm_num), trivial⟩
attribute [local irreducible] verify digest in
/-- At the table with a constant H a short response on a message of no session wins, if the caps hold. -/
theorem wins_short {z : Stand G} (hz : z.Capped) {all no y m} (hf : y.1 ∉ z.fallen) (hy : z.s.stored[no]? = some y) (hm : ∀ e ∈ z.s.sessions, e.2.2.1 ≠ m) :
    fixed Chain.table (stock all false (.forged no m ⟨take 48 Chain.full, 0, fun _ => false⟩) z) = .pure true := by
  have hc : z.Counts (.forged no m ⟨take 48 Chain.full, 0, fun _ => false⟩) :=
    ⟨hz, fun e he => Option.some.inj (hy.symm.trans he) ▸ hf⟩
  obtain ⟨j, key, v⟩ := y
  have hh : Adaptive.hash = MoulinMajority.hash := rfl
  have ok (k : PK) := MoulinMajority.Witness.More.verify_short k m (z := 0) (Finset.sup_le fun i _ => by simp [centred])
  simp only [stock, Stand.wins, if_pos hc, adversaryWins, hy, Option.elim_some, fixed_map, fixed_bind, call, fixed, PMF.pure_bind, hh,
    fixed_eval _ (MoulinMajority.Witness.More.noDraw_verify _ _ _), fixed_eval _ (MoulinMajority.Witness.noDraw_digest _ _), fixed_pure, PMF.pure_map]
  congr 1
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true ⟨ok _, fun e he _ _ => by simpa using hm e he⟩, decide_eq_true (by simp [Win.Stock, KeyOnly.weight])⟩

attribute [local irreducible] verify digest in
theorem hint_limit : HintLimit := by
  obtain ⟨xs, z, key, c, hp, -, hk, home, calm, -⟩ := key_three Chain.table _ MoulinMajority.Witness.Keyed.key_facts.1 MoulinMajority.Witness.Keyed.key_facts.2.2.1
  obtain ⟨no, hy⟩ := List.getElem?_of_mem ((hk.2.2 0 (by rw [home, three_members]; exact mem_univ _) _).2 rfl)
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (z.s.sessions.map (·.2.2.1)).toFinset
  have hc : z.Counts (.forged no m ⟨take 48 Chain.full, 0, fun _ => true⟩) := ⟨calm.capped, fun e he => calm.stored e (List.mem_of_getElem? he)⟩
  have hh : Adaptive.hash = MoulinMajority.hash := rfl
  have w : fixed Chain.table (z.wins false (.forged no m ⟨take 48 Chain.full, 0, fun _ => true⟩)) = .pure true := by
    simp only [Stand.wins, if_pos hc, adversaryWins, hy, Option.elim_some, fixed_bind, call, fixed, PMF.pure_bind, hh,
      fixed_eval _ (MoulinMajority.Witness.More.noDraw_verify _ _ _), fixed_eval _ (MoulinMajority.Witness.noDraw_digest _ _), fixed_pure]
    exact congrArg PMF.pure (decide_eq_true ⟨any_hints _ _ _, fun e he _ _ u => hm (List.mem_toFinset.2 (List.mem_map.2 ⟨e, he, u⟩))⟩)
  refine ⟨three, _, xs, z, no, m, _, three_fit, hp, w, fun all => ?_⟩
  rw [stock, fixed_map, w, PMF.pure_map, decide_eq_false (by simp [Win.Stock, KeyOnly.weight])]; rfl
theorem large_parties {t : Task large} (h : t.Ok) : t.parties = univ := eq_univ_of_card _ (le_antisymm (card_le_univ _) ((Fintype.card_fin 128).le.trans h.2.2.1))
def first : Party large := ⟨0, by decide⟩
theorem capped_after : ∀ (l : List (Party large)) (z : Stand large), first ∉ z.falls ++ l → (∀ a ∈ heads z.w, a.2.Ok) → z.opened = [] → z.Capped →
    (afterAll z l).Capped
  | [], _, _, _, _, c => c
  | j :: l, z, h, v, o, c => capped_after l (z.without j) (by simpa [Stand.without] using h) (by rw [heads, without_runs]; exact v) o
    (capped_fall (fun a m e => by
      simp only [Task.IsLeader, corrupt_at, large_parties (v _ (List.mem_map_of_mem m))] at e
      simp only [List.mem_append, List.mem_cons, not_or] at h
      exact h.2.1 (le_antisymm (Nat.zero_le _) (min_le_of_eq (mem_sdiff.2 ⟨mem_univ first, by simpa [Stand.fallen] using h.1⟩) e))) (by simp [o]) c)
theorem afterAll_sessions : ∀ (l : List (Party G)) (z : Stand G), (afterAll z l).s.sessions = z.s.sessions
  | [], _ => rfl
  | j :: l, z => afterAll_sessions l (z.without j)
open MoulinMajority.Witness (hon keyQ numberedC NoWave) in open MoulinMajority.Witness.More (firstReplies) in open MoulinMajority.Witness.Short (Early Late) in
/-- A key is made by moves that meet P. Then 63 parties fall, and a short response on a message of no session wins. -/
theorem won_by {P : MoulinMajority.Move (large.static ∅) → Prop} {t} (ht : t = .keygen 0) (shut : ∀ x, P x → NoWave x) (hS : ∀ j, P (.start j t))
    (hP : ∀ T δ, Early t T δ (firstReplies t) P (numberedC t 0))
    (hL : ∀ g l i κ D (o : _ → MoulinMajority.PartyState _), MoulinMajority.Witness.after t i l = .done κ → Late g t (hon t)
      (fun j => κ.out j (o j) + Pi.single .pad (MoulinMajority.padOver j t.parties (o j).streams .online)) (keyQ t D) P (((hon t).sort (· ≤ ·)).idxOf ·)) :
    ∃ (xs : List (Move large)) (l : List (Party large)) (z₀ : Stand large), (∀ x ∈ xs, ∃ y, P y ∧ y.up = x) ∧ Path Chain.table .init (xs.map .move) z₀ ∧
    (xs.map Act.move ++ l.map Act.fall).length ≤ 2 ^ 13 ∧ ∀ m, (∀ e ∈ z₀.s.sessions, e.2.2.1 ≠ m) →
      let o : Win := .forged 0 m ⟨take 48 Chain.full, 0, fun _ => false⟩; let p := script o (xs.map Act.move ++ l.map Act.fall)
      Leaves (fun r => #r.2.fallen = 63) (p.serve Stand.answer .init) ∧
      ∃ z, Walk Chain.table (p.serve Stand.answer .init) (o, z) ∧ ∀ all, Walk Chain.table (stock all false o z) true := by
  subst ht
  have all : (MoulinMajority.Task.keygen 0 : MoulinMajority.Task (large.static ∅)).parties = univ := large_members 0
  have hh : #(MoulinMajority.Witness.hon (MoulinMajority.Task.keygen 0 : MoulinMajority.Task (large.static ∅))) = 128 := by
    rw [MoulinMajority.Witness.hon, all]
    exact (congrArg card sdiff_empty).trans (card_fin 128)
  obtain ⟨xs, w, s, hp, hx, hs, good⟩ := MoulinMajority.Witness.Short.key_short (G := large.static ∅) (.keygen 0) (large_ok _ (by simp)) rfl
    ⟨subset_rfl, by rw [all]; exact ⟨first, mem_univ _⟩, by rw [all]; exact (card_fin 128).ge, trivial⟩
    (card_pos.1 (by rw [hh]; decide)) (by rw [hh]; decide) (by decide) hS hP hL
  obtain ⟨ys, z, hy, hz, hf, hst, calm⟩ := path_of_still large_no_reshare (calm_start []) (still_of_path (G := large) (C := ∅) hp)
  have op : z.opened = [] := path_opened (fun x m c ts msg q => by
    obtain ⟨x, m', rfl⟩ := List.mem_map.1 (hy.subset m)
    rcases x with _ | _ | _ | _ | (_ | _ | _ | _) <;> cases q
    exact shut _ (good _ m') _ _ _ rfl) hz
  have e : z.s.stored = s.up.stored := congrArg (·.2.stored) hst
  obtain ⟨y, hy0⟩ : ∃ y, z.s.stored[0]? = some y := by
    rw [e, up_stored]; obtain ⟨a, b, u⟩ := List.exists_cons_of_ne_nil hs; rw [u]; exact ⟨_, rfl⟩
  obtain ⟨F, sub, hC⟩ := exists_subset_card_eq (s := (univ.erase first).erase y.1) (n := 63)
    (le_trans (by rw [card_erase_of_mem (mem_univ _), card_univ, show Fintype.card (Party large) = 128 from Fintype.card_fin 128]; decide) pred_card_le_card_erase)
  have out (j) (h : j ∈ F.toList) : j ≠ y.1 ∧ j ≠ first := by simpa using sub (mem_toList.1 h)
  have go (o : Win) (z : Stand large) (h : z.falls = []) := script_falls o F.toList z (by rw [h]; exact F.nodup_toList)
    (by rw [h, List.nil_append, toList_toFinset]; exact large_bears hC.le)
  have fl (z : Stand large) (h : z.falls = []) : (afterAll z F.toList).fallen = F := by rw [Stand.fallen, afterAll_falls, h, List.nil_append, toList_toFinset]
  refine ⟨ys, F.toList, z, fun x m => (List.mem_map.1 (hy.subset m)).imp fun y u => ⟨good _ u.1, u.2⟩, hz, ?_, fun m hm =>
    ⟨script_moves _ _ (fun z h => by rw [go _ z h]; exact (congrArg card (fl z h)).trans hC) ys _ rfl, afterAll z F.toList,
    script_walk _ (hz.append (path_falls (by rw [hf]; exact F.nodup_toList) (by rw [hf]; simpa [Stand.init] using large_bears hC.le))),
    fun all => MoulinMajority.Witness.walk_of_mem_fixed _ _ ?_⟩⟩
  · have := hy.length_le
    rw [hh] at hx; simp only [List.length_append, List.length_map, length_toList, hC] at this ⊢; omega
  rw [wins_short (y := y) (capped_after _ z (by rw [hf]; exact fun h => (out _ h).2 rfl) (fun a h => by
      obtain ⟨b, mb, rfl⟩ := List.mem_map.1 h; exact (calm.prep b mb).2) op calm.capped)
    (by rw [fl z hf]; exact fun h => (out _ (mem_toList.2 h)).1 rfl) (by rw [afterAll_stored]; exact hy0)
    fun e he => hm e (afterAll_sessions _ z ▸ he)]
  exact (PMF.mem_support_pure_iff _ _).2 rfl
theorem won : ∃ (xs : List (Move large)) (l : List (Party large)) (o : Win) (z : Stand large), let p := script o (xs.map Act.move ++ l.map Act.fall)
    (xs.map Act.move ++ l.map Act.fall).length ≤ 2 ^ 13 ∧ Leaves (fun r => #r.2.fallen = 63) (p.serve Stand.answer .init) ∧
    Walk Chain.table (p.serve Stand.answer .init) (o, z) ∧ Walk Chain.table (stock false false o z) true := by
  obtain ⟨xs, l, z₀, -, -, len, h⟩ := won_by rfl (fun _ => id) (fun _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ => nofun) fun _ _ _ _ _ _ _ _ _ _ _ _ => nofun
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (z₀.s.sessions.map (·.2.2.1)).toFinset
  obtain ⟨f, z, a, b⟩ := h m fun e he u => hm (List.mem_toFinset.2 (List.mem_map.2 ⟨e, he, u⟩))
  exact ⟨xs, l, _, z, len, f, a, b false⟩
theorem chance_pos {A : Attacker large Win} {all o z} (h : Walk Chain.table ((A ()).serve Stand.answer .init) (o, z))
    (h' : Walk Chain.table (stock all false o z) true) : 0 < (gameFalls (stock all false)).chance A := by
  rw [chance_eq]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Walk.lazy (O := Chain.table) (fun x => ?_) ?_ _ nofun)) (PMF.apply_ne_top _ _)
  · cases x <;> exact PMF.mem_support_uniformOfFintype _
  simp only [Game.play, gameFalls, Game.on, raise_lower, play]
  exact (Walk.pure _).bind (h.bind h')
theorem large_sized {M : ℕ} (h : M ≤ 2 ^ 90) : Sized large M := ⟨large_fit, le_rfl, le_rfl, le_rfl, h⟩
theorem can_be_won : CanBeWon := by
  obtain ⟨xs, l, o, z, len, f, a, b⟩ := won
  exact ⟨xs, l, o, fun n hn M hM => ⟨large_sized (mem_Icc.1 hM).2, (mem_Icc.1 hn).2, fun _ => script_calls _ _ _ _ (len.trans (mem_Icc.1 hn).1),
    fun _ => script_calls _ _ _ _ (len.trans (mem_Icc.1 hM).1)⟩, f, chance_pos a b⟩
open Shared.Gauss.Top in
theorem can_be_won_quantum : CanBeWonQuantum := by
  obtain ⟨xs, l, o, z, len, f, a, b⟩ := won
  generalize xs.map Act.move ++ l.map Act.fall = xs at len f a
  let x : Act large := .move (.online (.ora (.h [])))
  have s : (layered x (script o xs) : Quantum.Attacker Unit _ Act.Reply Win).shadow = fun _ => .ask x fun _ => script o xs := funext (layered_shadow _ _)
  refine ⟨layered x (script o xs), large_sized (by norm_num), ⟨mass_one, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl,
    after_caps _ _ (script_calls _ _ _ _ len)⟩⟩, ?_⟩
  rw [s]
  exact ⟨fun _ => ⟨Nat.zero_le _, fun _ => script_calls _ _ _ _ len⟩, fun _ => f, chance_pos (.ask a) b⟩
end MoulinMajority.Adaptive.Witness.Won
