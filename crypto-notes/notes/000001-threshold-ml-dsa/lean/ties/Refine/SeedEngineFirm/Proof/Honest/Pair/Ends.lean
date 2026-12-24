import Refine.SeedEngineFirm.Proof.Honest.Pair.Reply
/-! # The replies to Join and to the lock, and all replies -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Pair
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Codes
open Safe (Good now_eq)
open Refine.SeedEngineFirm.Desk (naming)
variable {x : Member} {P : Plan} {D D' : Desk} {m replies : List Bytes} {out : Bytes} {aes : Cipher} {k : keys.Keys}

theorem commit_zero (h : FirmOk P) : commitIn P 0 = none := Option.eq_none_iff_forall_ne_some.2 fun c e => by
  obtain ⟨a, b⟩ := Desk.commitIn_some e
  have := (Desk.tally_ok h a).rounds.1
  omega
theorem seen_ne {y : Desk} (h : y.views ≠ []) : seen y = y.views := if_neg h
theorem views_ne (L : Logs x) : x.views ≠ [] := List.ne_nil_of_length_pos (by rw [L.1]; omega)
theorem start_publics (P : Plan) (j : ℕ) (y : Mem) : (linkStart P j y).publics = y.publics :=
  Safe.dealt_publics (f := enterN) (fun m _ => List.foldlRecOn (motive := fun a : Mem => a.publics = m.publics) _ _ rfl fun _ e _ _ => e) y
/-- What a reply gives at a party that was in Join. -/
def Joined (aes : Cipher) (k : keys.Keys) (x : Member) (reply : Bytes) (D' : Desk) : Prop := reply.length < 2 ^ 32 ∧
  (x.On k → ∀ a, x.take aes k reply = .ok a → a.1 = (if D'.passed = some false then .error .Test else .ok ()) ∧ Idle a.2 D')
theorem take_joining (now : x.now = .Joining) (fit : x.On k) {reply a} (e : x.take aes k reply = .ok a) :
    ∃ b, x.joining aes k reply = .ok b ∧ closing x b = a := by
  rw [Member.take, if_pos ⟨fit, .inl now⟩, if_pos now] at e
  exact halts_map.1 e

theorem root_reply (C : Safe.Core x.toParty) (L : Logs x) (d : x.done = 0) {entry} (now : x.now = .Joining) (se : x.sent[0]! = []) (E : Even x D 0)
    (N : Notes x D) (f : D.commits = []) (g : entryOf [.K] entry ≠ none) (t : x.tally = some ⟨joinName x, x.g, entry, none, false⟩)
    (e : m[rank x]! = commitOf (joinName x) x.g x.me entry) (s : coordinateFirm x.plan D m = (.ok replies, D')) :
    Joined aes k x replies[rank x]! D' := by
  replace s := step_ok E.1 s
  obtain ⟨hm, D0, n, s, rfl, hn⟩ := s
  obtain ⟨lg, el⟩ := entered_eq D
  rw [stepOf, if_pos rfl, el] at s
  replace s := (naming_ok s).2
  rw [if_pos f] at s
  obtain ⟨e1, rfl⟩ := Prod.mk.inj s
  obtain rfl := Except.ok.inj e1
  have lt : rank x < m.length := hm ▸ ranks_length C.1 ▸ rank_lt C
  rw [getElem!_pos _ _ (by simpa using lt), List.getElem_map, show D.g = x.g from E.2.1]
  refine ⟨by rw [rootOf, Desk.digest_length]; norm_num, fun fit a ea => ?_⟩
  obtain ⟨b, eb, rfl⟩ := take_joining now fit ea
  rw [Member.joining, if_pos se, Member.takeRoot, t] at eb
  simp only [rootOf, Desk.digest_length, and_self, if_true] at eb
  obtain rfl := halts_pure.1 eb
  obtain ⟨ns, ph⟩ := now_eq now nofun
  rw [closing, if_pos rfl]
  refine ⟨rfl, fun _ => ⟨se, ⟨by simpa [f] using hn, rfl, (seen_ne (E.2.2 ▸ views_ne L)).trans E.2.2⟩, N, entry, ⟨hm, e, g⟩, rfl⟩,
    fun c => ?_, fun c => ?_⟩ <;> exact nomatch ph.symm.trans (now_eq c nofun).2
theorem list_reply (C : Safe.Core x.toParty) (L : Logs x) (d : x.done = 0) (now : x.now = .Joining) (se : x.sent[0]! ≠ []) (E : Even x D 0)
    (N : Notes x D) (B : Bound x D (joinName x) x.g [.K] out) (t : x.tally = some ⟨joinName x, x.g, out, some (rootOf (joinName x) x.g D.commits), true⟩)
    (e : m[rank x]! = out) (s : coordinateFirm x.plan D m = (.ok replies, D')) : Joined aes k x replies[rank x]! D' := by
  replace s := step_ok E.1 s
  obtain ⟨hm, D0, n, s, rfl, hn⟩ := s
  obtain ⟨lg, el⟩ := entered_eq D
  have lt : rank x < m.length := hm ▸ ranks_length C.1 ▸ rank_lt C
  have f : D.commits ≠ [] := List.ne_nil_of_length_pos (by rw [B.1]; omega)
  rw [stepOf, if_pos rfl, el] at s
  obtain ⟨len, s⟩ := naming_ok s
  rw [if_neg f] at s
  obtain ⟨ok, s⟩ := naming_ok s
  obtain ⟨e1, rfl⟩ := Prod.mk.inj s
  obtain rfl := Except.ok.inj e1
  have iff := passes_iff C hm B.1 (e ▸ t) (by rw [joinName, ← show D.g = x.g from E.2.1]; exact ok)
  rw [id, others_at lt]
  refine ⟨?_, fun fit a ea => ?_⟩
  · have := listed_le (preparers x.plan)
    rw [flatten_length fun b hb => all_ranks (Q := (·.length = 64)) C.1 hm (fun j hj => not_not.1 (len j hj)) b (List.mem_of_mem_eraseIdx hb),
      List.length_eraseIdx_of_lt lt, hm, ranks_length C.1]
    omega
  obtain ⟨b, eb, rfl⟩ := take_joining now fit ea
  obtain ⟨ns, ph⟩ := now_eq now nofun
  rw [Member.joining, if_neg se, iff] at eb
  split at eb <;> rename_i c
  · obtain rfl := halts_pure.1 (need_bind.1 eb).2
    rw [closing, if_neg (by rw [ph]; nofun)]
    refine ⟨(if_neg fun q => of_decide_eq_false (Option.some.inj q) c).symm, fun q => (nomatch (now_eq q nofun).2), fun _ => ⟨⟨by simpa [f, d] using hn, E.2.1, (seen_ne (E.2.2 ▸ views_ne L)).trans E.2.2⟩,
      fun run => ⟨fun p hp u hu => Eq.trans ?_ ((N run).1 p hp u hu), (N run).2⟩, fun _ _ => update_self .., by simp [d, commit_zero C.1]⟩,
      fun q => nomatch (now_eq q nofun).2⟩
    dsimp only
    split
    · rw [start_publics]; rfl
    · rfl
  · obtain rfl := halts_pure.1 eb
    rw [closing, if_neg (by rw [ph]; nofun)]
    exact ⟨(if_pos (congrArg some (decide_eq_false c))).symm, idle_off (fun q => nomatch (now_eq q nofun).2) (fun q => nomatch (now_eq q nofun).2) fun q => nomatch (now_eq q nofun).2⟩
theorem lock_reply (G : Good x) (L : Logs x) (now : x.now = .Locked) (st : x.stage = .Verdict) (E : Even x D (x.done + 1)) (N : Notes x D)
    (d : x.done = rounds x.plan) (run : x.plan.run = false) (s : coordinateFirm x.plan D m = (.ok replies, D')) :
    ∃ y, x.finish replies[rank x]! = .ok (.ok D'.g, y) ∧ y.now = .Ready := by
  have C := G.1
  replace s := step_ok E.1 s
  obtain ⟨hm, D0, n, s, rfl, -⟩ := s
  obtain ⟨lg, el⟩ := entered_eq D
  have lv := rank_lt C
  have lt : rank x < m.length := hm ▸ ranks_length C.1 ▸ lv
  rw [stepOf, if_neg (by omega), if_neg (by omega), el] at s
  obtain ⟨len, s⟩ := naming_ok s
  obtain ⟨ok, s⟩ := naming_ok s
  obtain ⟨e1, rfl⟩ := Prod.mk.inj s
  obtain rfl := Except.ok.inj e1
  have all := all_ranks (Q := (·.length = 32)) C.1 hm fun j hj => not_not.1 (len j hj)
  obtain ⟨ns, ph⟩ := now_eq now nofun
  have there := ((G.2 ns).2.1 ph).2
  have me : (listed (preparers x.plan))[rank x] = x.me := List.getElem_idxOf _
  rw [others_at lt, Member.finish, if_neg (by simp [now, st]), if_neg, need, if_pos ⟨run, fun j hj => there j (List.mem_of_mem_erase hj)⟩]
  swap
  · rw [flatten_length fun b hb => all b (List.mem_of_mem_eraseIdx hb), List.length_eraseIdx_of_lt lt, hm, ranks_length C.1]
    exact not_not.2 (congrArg _ (List.length_erase_of_mem C.listed).symm)
  refine ⟨_, (if_pos fun j hj => ?_).trans (by rw [show D.g = x.g from E.2.1]; rfl), by simp [Member.now]⟩
  obtain ⟨ne, mem⟩ := (listed_nodup _).mem_erase_iff.1 hj
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
  have := not_not.1 (ok i ((mem_ranks C.1).2 hi))
  rw [holder_eq C.1 hi, show seen D = x.views from E.2.2, L.2.1, getElem!_pos m i (hm ▸ ranks_length C.1 ▸ hi)] at this
  rw [← me, piece_others (hm.trans (ranks_length C.1)) all lv hi (fun c => ne (by subst c; exact me)), ← this, Member.noteOf,
    (listed_nodup _).idxOf_getElem, Check.shownAt]
  cases q : (step x.plan (locks x.plan)[i]!).public with
  | none => rfl
  | some u => exact congrArg _ ((N run).1 _ (lock_facts C.1 run hi).1 u q)
theorem take_off (a : x.now ≠ .Joining) (b : x.now ≠ .Working) (reply : Bytes) : x.take aes k reply = .ok (.error .Order, x) :=
  if_neg fun c => c.2.elim a b

/-- **A reply,** in each phase. -/
theorem Posted.reply (W : Words64) (B : Proof.Below) (G : Good x) (L : Logs x) (N : OwnNotes x.plan) (h : Posted x D out) (fit : x.On k)
    (e : m[rank x]! = out) (s : coordinateFirm x.plan D m = (.ok replies, D')) :
    (x.now = .Joining ∨ x.now = .Working → replies[rank x]!.length ≤ Usize.max) ∧ (∀ a, x.take aes k replies[rank x]! = .ok a →
      ((x.now = .Joining → a.1 = if D'.passed = some false then .error .Test else .ok ()) ∧
      (x.now = .Working → (a.1 = .ok () ∨ a.1 = .error .Test) ∧ a.2.views = D'.views ∧
        ∀ c ∈ revealIn x.plan (x.done + 1), a.2.passed[c]? = D'.passed)) ∧ Idle a.2 D') ∧
    (x.now = .Locked → ∃ y, x.finish replies[rank x]! = .ok (.ok D'.g, y) ∧ y.now = .Ready) := by
  have um := umax W
  have join (now : x.now = .Joining) (J : x.done = 0 → Joined aes k x replies[rank x]! D') := And.intro now
    (J ((G.2 (now_eq now nofun).1).1 (now_eq now nofun).2).2.2.1)
  cases h with
  | commit entry a b E d f g i j =>
    obtain ⟨-, J⟩ := join a fun z => root_reply G.1 L z a b E d f g i (e.trans j) s
    exact ⟨fun _ => by have := J.1; omega, fun y ey => ⟨⟨fun _ => (J.2 fit y ey).1, by simp [a]⟩, (J.2 fit y ey).2⟩, by simp [a]⟩
  | reveal a b E d f g =>
    obtain ⟨-, J⟩ := join a fun z => list_reply G.1 L z a b E d f g e s
    exact ⟨fun _ => by have := J.1; omega, fun y ey => ⟨⟨fun _ => (J.2 fit y ey).1, by simp [a]⟩, (J.2 fit y ey).2⟩, by simp [a]⟩
  | round h =>
    obtain ⟨len, R⟩ := h.reply (aes := aes) (k := k) G.1 L N e s
    have now : x.now = x.phase := if_neg (by rw [h.phase.1]; nofun)
    have ph : x.now = .Closed ∨ x.now = .Working := by have := h.phase.2; rw [now]; split at this; exacts [.inl this, .inr this]
    refine ⟨fun _ => ?_, fun a ea => ?_, fun c => by simp [c] at ph⟩
    · have := G.1.1.kind.2.2.2.2.2
      have := h.round
      have m32 := (mem_listed.1 G.1.listed).1
      have e1 := word_val (n := x.done + 1) (by omega)
      have e2 := word_val (n := x.me) (by omega)
      obtain ⟨z, -, ez⟩ := spec_imp_exists ((B.onFirm W _ G.1.1).1 (Build.word (x.done + 1)) (Build.word x.me) (by omega) (by omega) (by omega)).2
      rw [len, ← e1, ← e2, ← ez]
      scalar_tac
    rcases ph with c | c
    · rw [take_off (by simp [c]) (by simp [c])] at ea
      cases ea
      exact ⟨⟨by simp [c], by simp [c]⟩, idle_off (by simp [c]) (by simp [c]) (by simp [c])⟩
    · obtain ⟨r1, r2, r3, r4⟩ := R fit c a ea
      exact ⟨⟨by simp [c], fun _ => ⟨r1, r2.1, r3⟩⟩, r4⟩
  | lock a b E d f g i =>
    refine ⟨by simp [a], fun y ey => ?_, fun _ => lock_reply G L a b E d f g s⟩
    rw [take_off (by simp [a]) (by simp [a])] at ey
    cases ey
    exact ⟨⟨by simp [a], by simp [a]⟩, idle_off (by simp [a]) (by simp [a]) (by simp [b])⟩

end Refine.SeedEngineFirm.Honest.Pair
