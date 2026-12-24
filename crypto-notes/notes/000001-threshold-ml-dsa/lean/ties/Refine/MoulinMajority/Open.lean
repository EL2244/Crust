import Refine.MoulinMajority.Statement.Open
import Refine.MoulinMajority.Reaches
import MoulinMajority.Witness.Events.All
open MoulinMajority
noncomputable section
namespace Refine.Moulin.Open
open Rust hiding le
open Classical Finset Common Aeneas.Std moulin_majority
variable {G : Setup} {k : Kit G} {X : Tables} {u : Fin 2 → Fin 64 → Fin 256} {w : World G}

theorem after_eq {β : Type} {r : Result β} {x : β} (h : r = .ok x) (f) : w.after r f = f x := h ▸ after_ok ..
theorem after_fails {β : Type} {r : Result β} (h : ∀ x, r ≠ .ok x) (f) : w.after r f = (none, { w with broke := true }) := dif_neg fun ⟨x, e⟩ => h x e
theorem hears : Hears := ⟨fun _ => rfl, fun a h => by cases a <;> cases h <;> simp⟩
theorem committees : TakesCommittees k X u w := fun ρ y c f new ne hon bad rd => by
  simp only [World.move, World.register]
  rw [if_pos ⟨f, new, ne, fun j hj => by
    split_ifs with b
    exacts [bad j (mem_inter.2 ⟨hj, b⟩), hon j (mem_sdiff.2 ⟨hj, b⟩)]⟩, after_eq rd]
  exact ⟨rfl, rfl⟩
theorem first_gives {σ : Type} {w' : World G} (s : w'.sessions = w.sessions) (e : σ → Session G) (call : Result (core.result.Result (σ × alloc.vec.Vec U8) Abort)) :
    FirstGives w (w'.after call fun | .Ok (s, m) => (some (bytes m.val), { w' with sessions := w'.sessions ++ [e s] }) | .Err a => (heard a, w')) e call :=
  ⟨fun _ _ h => by rw [after_eq h]; exact ⟨rfl, s ▸ rfl⟩, fun x a h q => by rw [after_eq h]; rcases x with ⟨_, _⟩ | _ <;> cases q; rfl, fun h => by rw [after_fails h]⟩
theorem tasks : TakesTasks k X u w := fun j hj task len ρ y c nm => by
  refine ⟨fun k1 room led home => ?_, fun x held => ⟨fun k1 k3 home => ?_, fun ρ' y' c' k3 room nm' ne =>
    have k1 : part task 1 ≠ [1] := by rw [k3]; decide
    ⟨fun home => ?_, fun home => ?_⟩⟩⟩ <;> simp only [World.move]
  · rw [if_pos ⟨hj, len, fun _ => room, fun _ => led⟩]
    unfold World.start; erw [nm]; dsimp only
    rw [if_pos k1, if_pos home]; exact first_gives rfl ..
  · rw [if_pos ⟨hj, len, fun a => (a.elim k1 k3).elim, fun a => (k1 a.1).elim⟩]
    unfold World.start; erw [nm]; dsimp only
    rw [if_neg k1]; erw [held]; dsimp only
    rw [if_pos k3, if_pos home]; exact first_gives rfl ..
  · rw [if_pos ⟨hj, len, fun _ => room, fun a => (k1 a.1).elim⟩]
    unfold World.start; erw [nm]; dsimp only
    rw [if_neg k1]; erw [held, nm']; dsimp only
    rw [if_neg (not_not.2 k3), if_neg ne, if_pos home]; exact first_gives rfl ..
  · rw [if_pos ⟨hj, len, fun _ => room, fun a => (k1 a.1).elim⟩]
    unfold World.start; erw [nm]; dsimp only
    rw [if_neg k1]; erw [held, nm']; dsimp only
    rw [if_neg (not_not.2 k3), if_neg ne, if_neg (home ▸ ne), if_pos home]; exact first_gives rfl ..
theorem replies : TakesReplies k X u w := fun c e he y len new => by
  have go : World.move k X u (.reply c y) w = let id := e.id.getD (List.ofFn (X.call (.hash (sessionInput e.task y)))); let r := w.round X c e id y (arr _ (u 0))
      (r.1, if r.1.isSome then { r.2 with sessions := r.2.sessions.modify c ({ · with id := some id }) } else r.2) := by
    simp only [World.move, if_pos len, World.reply, he]
    rw [if_neg fun ⟨a, e', m, p, q⟩ => new a e' m p q]
  have lt := (List.getElem?_eq_some_iff.1 he).1
  have here (a : Session G) (f : Session G → Session G) : ((w.sessions.set c a).modify c f)[c]? = some (f a) := by simp [lt]
  dsimp only at go ⊢
  generalize hr : w.round X c e _ y _ = r at go
  rw [go]; clear go new
  rcases e with ⟨j, t, base, st, i⟩
  cases st <;> simp only [World.round] at hr ⊢
  case signs =>
    rintro p ⟨⟨_, _, _, _, _⟩, hb, rfl⟩
    rw [Option.mem_def.1 hb] at hr; dsimp only at hr
    refine ⟨fun s m => ⟨fun h => ?_, fun x h => ?_⟩, fun x a h q => ?_, fun h => ?_⟩
    · erw [after_eq h] at hr; cases hr; exact ⟨rfl, here ..⟩
    · erw [after_eq h] at hr; cases hr; exact ⟨rfl, trivial⟩
    · erw [after_eq h] at hr; rcases x with ⟨_ | _, _⟩ <;> cases q; cases hr; rfl
    · erw [after_fails h] at hr; cases hr; rfl
  case confirmKey | confirmMove =>
    refine ⟨fun h => ?_, fun x a h q => ?_, fun h => ?_⟩
    · erw [after_eq h] at hr; cases hr; exact List.mem_cons_self
    · erw [after_eq h] at hr; rcases x with _ | _ <;> cases q; cases hr; rfl
    · erw [after_fails h] at hr; cases hr; rfl
  case key | move | batch =>
    refine ⟨fun s m => ⟨fun h => ?_, fun x h => ?_⟩, fun x a h q => ?_, fun h => ?_⟩
    · erw [after_eq h] at hr; cases hr; exact ⟨rfl, here ..⟩
    · erw [after_eq h] at hr; cases hr
      first
        | exact ⟨rfl, by cases base <;> rfl, here ..⟩
        | exact ⟨rfl, fun z hz => by cases hz; exact ⟨by cases base <;> rfl, here ..⟩⟩
        | exact ⟨rfl, fun z hz => by cases hz; exact here ..⟩
    · erw [after_eq h] at hr; rcases x with ⟨_ | _, _⟩ <;> cases q; cases hr; rfl
    · erw [after_fails h] at hr; cases hr; rfl
theorem stops : TakesStops k X u w := fun c e s he st => by
  simp only [World.move, World.stop, he, st]
  exact ⟨fun m h => by erw [after_eq h]; rfl, nofun, fun h => by erw [after_fails h]⟩
theorem requests : TakesRequests k X u w := fun c e b he st request len => by
  have lt := (List.getElem?_eq_some_iff.1 he).1
  rcases e with ⟨j, t, base, st', i⟩
  obtain rfl : st' = .ready b := st
  simp only [World.move, if_pos len, World.sign, he]
  refine ⟨fun s m b' h => by erw [after_eq h]; exact ⟨rfl, rfl⟩, fun a b' h => by erw [after_eq h]; simp [World.put, lt], fun x a h q => ?_, fun h => by erw [after_fails h]⟩
  erw [after_eq h]; rcases x with ⟨⟨_, _⟩ | _, _⟩ <;> cases q; rfl

/-- What a call keeps that names no session but c. -/
structure Same (c : Option ℕ) (w w' : World G) : Prop where
  (count : w'.count = w.count := by rfl) (signed : w'.signed = w.signed := by rfl)
  (committees : w.committees <:+ w'.committees := by first | exact List.suffix_rfl | exact List.suffix_cons ..)
  (shares : w.shares <:+ w'.shares := by first | exact List.suffix_rfl | exact List.suffix_cons ..)
  (reported : w.reported <:+ w'.reported := by first | exact List.suffix_rfl | exact List.suffix_cons ..)
  (broke : w.broke → w'.broke := by first | exact fun h => h | exact fun _ => rfl)
  (sessions : ∀ i < w.sessions.length, some i ≠ c → w'.sessions[i]? = w.sessions[i]? := by
    first
      | exact fun _ _ _ => rfl
      | exact fun _ h _ => List.getElem?_append_left h
      | exact fun _ _ h => List.getElem?_set_ne fun e => h (congrArg some e.symm)
      | exact fun _ l h => (List.getElem?_append_left (by simpa [World.put] using l)).trans (List.getElem?_set_ne fun e => h (congrArg some e.symm)))
theorem after_same {β : Type} {c} (r : Result β) (f : β → Option Bytes × World G) (h : ∀ x, Same c w (f x).2) : Same c w (w.after r f).2 := by
  unfold World.after; split
  exacts [h _, {}]
theorem committee_same (ρ y) : Same none w (w.register k ρ y).2 := by
  unfold World.register; split
  · exact after_same _ _ fun x => by cases x <;> exact {}
  · exact {}
theorem start_same (j task u) : Same none w (w.start k X j task u).2 := by
  unfold World.start; dsimp only
  repeat' split
  all_goals first | (refine after_same _ _ fun x => ?_; rcases x with ⟨_, _⟩ | _ <;> exact {}) | exact {}
theorem round_same (c e id y u) : Same (some c) w (w.round X c e id y u).2 := by
  unfold World.round; dsimp only
  repeat' split
  all_goals first | refine after_same _ _ fun x => ?_ | exact {}
  all_goals first
    | (rcases x with ⟨(_ | ⟨_ | _, _⟩) | _, _⟩ <;> exact {})
    | (rcases x with ⟨(_ | _) | _, _⟩ <;> exact {})
    | (rcases x with _ | _ <;> exact {})
theorem reply_same (c y u) : Same (some c) w (w.reply X c y u).2 := by
  unfold World.reply
  split
  · exact {}
  dsimp only
  split
  · exact {}
  split
  · exact let h := round_same c _ _ y u; ⟨h.1, h.2, h.3, h.4, h.5, h.6, fun i l n => (List.getElem?_modify_ne _ _ fun e => n (congrArg some e.symm)).trans (h.7 i l n)⟩
  · exact round_same ..
theorem stop_same (c) : Same (some c) w (w.stop X c).2 := by
  unfold World.stop
  repeat' split
  all_goals first | exact after_same _ _ fun _ => {} | exact {}
theorem sign_same (c request) : letI := X.ext; Same (some c) w (w.sign X c request).2 ∨ ∃ e b s b', w.sessions[c]? = some e ∧ e.stands = .ready b ∧
    sign.Batch.sign b (slice request) (slice (part request 2)) = .ok (.Ok s, b') ∧ Same (some c) { w with signed := (e, request) :: w.signed } (w.sign X c request).2 := by
  unfold World.sign
  split
  · next h =>
    unfold World.after; split
    · next ex =>
      have sp := ex.choose_spec
      generalize ex.choose = x at sp
      rcases x with ⟨⟨_, _⟩ | _, _⟩
      exacts [.inr ⟨_, _, _, _, h, rfl, sp, {}⟩, .inl {}]
    · exact .inl {}
  · exact .inl {}
theorem counts : CountsStarts k X u w := fun x => by
  have of_same (h : (World.move k X u x w).2.count = w.count) : let n := (World.move k X u x w).2.count
      n.keying ≤ w.count.keying + 1 ∧ n.led ≤ w.count.led + 1 ∧ (n.keying ≠ w.count.keying → ∃ j task, x = .start j task ∧ (part task 1 = [1] ∨ part task 1 = [3])) ∧
      (n.led ≠ w.count.led → ∃ j task, x = .start j task ∧ part task 1 = [1] ∧ ∀ i ∈ G.members (G.committee j) \ G.corrupt, j ≤ i) := by
    dsimp only; rw [h]
    exact ⟨Nat.le_succ _, Nat.le_succ _, fun a => (a rfl).elim, fun a => (a rfl).elim⟩
  cases x with
  | ora | fn => exact of_same rfl
  | committee => exact of_same (committee_same ..).count
  | reply => exact of_same (by simp only [World.move]; split; exacts [(reply_same ..).count, rfl])
  | stop => exact of_same (stop_same _).count
  | sign c request => exact of_same (by simp only [World.move]; split; exacts [(sign_same c request).elim (·.count) fun ⟨_, _, _, _, _, _, _, h⟩ => h.count, rfl])
  | start j task =>
    by_cases a : w.count.Admits k j task
    swap; · exact of_same (by simp only [World.move, if_neg a])
    have h := start_same (k := k) (X := X) (w := { w with count := w.count.after j task }) j task fun i => arr _ (u i)
    simp only [World.move, if_pos a]
    rw [h.count]
    refine ⟨?_, ?_, fun n => ⟨j, task, rfl, by_contra fun c => n ?_⟩, fun n => ⟨j, task, rfl, by_contra fun c => n ?_⟩⟩ <;> simp only [Count.after]
    · split <;> omega
    · split <;> omega
    · rw [if_neg (show ¬ Keying task from c)]; rfl
    · rw [if_neg fun l => c ⟨l.1, fun i hi => min_le_of_eq hi l.2⟩]; rfl
theorem keeps : KeepsRecords k X u w := fun x => by
  cases x with
  | ora | fn => exact ⟨List.suffix_rfl, List.suffix_rfl, List.suffix_rfl, id, fun _ _ _ => rfl, fun _ => .inl⟩
  | committee ρ y => exact let h := committee_same (k := k) (w := w) ρ y; ⟨h.3, h.4, h.5, h.6, fun i l _ => h.7 i l nofun, fun _ m => .inl (h.2 ▸ m)⟩
  | stop c => exact let h := stop_same (X := X) (w := w) c; ⟨h.3, h.4, h.5, h.6, fun i l n => h.7 i l fun e => (n []).2.1 (by cases e; rfl), fun _ m => .inl (h.2 ▸ m)⟩
  | reply c y =>
    have h : Same (some c) w (World.move k X u (.reply c y) w).2 := by simp only [World.move]; split; exacts [reply_same .., {}]
    exact ⟨h.3, h.4, h.5, h.6, fun i l n => h.7 i l fun e => (n y).1 (by cases e; rfl), fun _ m => .inl (h.2 ▸ m)⟩
  | start j task =>
    simp only [World.move]; split
    · exact let h := start_same (k := k) (X := X) (w := { w with count := w.count.after j task }) j task fun i => arr _ (u i)
        ⟨h.3, h.4, h.5, h.6, fun i l _ => h.7 i l nofun, fun _ m => .inl (h.2 ▸ m)⟩
    · exact ⟨List.suffix_rfl, List.suffix_rfl, List.suffix_rfl, id, fun _ _ _ => rfl, fun _ => .inl⟩
  | sign c request =>
    simp only [World.move]; split
    swap; · exact ⟨List.suffix_rfl, List.suffix_rfl, List.suffix_rfl, id, fun _ _ _ => rfl, fun _ => .inl⟩
    rcases sign_same (X := X) (w := w) c request with h | ⟨e, b, s, b', he, st, cl, h⟩ <;>
      refine ⟨h.3, h.4, h.5, h.6, fun i l n => h.7 i l fun e => (n request).2.2 (by cases e; rfl), fun p m => ?_⟩ <;> rw [h.2] at m
    · exact .inl m
    · rcases List.mem_cons.1 m with rfl | m
      exacts [.inr ⟨c, b, s, b', rfl, he, st, cl⟩, .inl m]
theorem hands : Hands := ⟨hears, fun _ _ _ _ _ => ⟨committees, tasks, replies, stops, requests, counts, keeps⟩⟩

theorem mem_take {α : Type} [LinearOrder α] {S : Finset α} {j : α} {n : ℕ} (hj : j ∈ S) : j ∈ (S.sort (· ≤ ·)).take n ↔ #{i ∈ S | i < j} < n := by
  obtain ⟨a, b, e⟩ := List.append_of_mem ((mem_sort (· ≤ ·)).2 hj)
  have srt := S.sortedLT_sort.pairwise; rw [e] at srt
  obtain ⟨pa, pb, ab⟩ := List.pairwise_append.1 srt
  have : {i ∈ S | i < j} = a.toFinset := by
    ext i
    rw [mem_filter, ← mem_sort (· ≤ ·), e, List.mem_toFinset, List.mem_append, List.mem_cons]
    refine ⟨fun ⟨h, l⟩ => h.resolve_right fun h => h.elim l.ne fun h => l.not_gt ((List.pairwise_cons.1 pb).1 i h), fun h => ⟨.inl h, ab i h j List.mem_cons_self⟩⟩
  rw [this, List.toFinset_card_of_nodup (pa.imp ne_of_lt), e, List.take_append]
  refine ⟨fun h => by_contra fun c => ?_, fun h => List.mem_append_right _ ?_⟩
  · rw [Nat.sub_eq_zero_of_le (not_lt.1 c), List.take_zero, List.append_nil] at h
    exact (ab j (List.mem_of_mem_take h) j List.mem_cons_self).false
  · obtain ⟨p, hp⟩ : ∃ p, n - a.length = p + 1 := ⟨n - a.length - 1, by omega⟩
    rw [hp]; exact List.mem_cons_self
theorem holders_iff {e : Session G} {j : Party G} : j ∈ World.holders e ↔ Signer e j := by
  simp only [World.holders, Signer, List.contains_iff_mem]
  split_ifs with p
  · rw [List.mem_toFinset]
    exact ⟨fun h => have m := (mem_sort _).1 (List.mem_of_mem_take h); ⟨m, fun _ => by convert (mem_take m).1 h⟩, fun h => (mem_take h.1).2 (by convert h.2 p)⟩
  · exact ⟨fun h => ⟨h, fun a => (p a).elim⟩, (·.1)⟩
theorem unsigned : Unsigned := fun G X w no m σ key v x hx rd ok un => ⟨x, hx, key, v, rd, ok, fun e he z hz o all em => by
  obtain ⟨j, hj, sj, no'⟩ := un e he z hz o em
  obtain ⟨e', he', p, q⟩ := all j (mem_sdiff.2 ⟨holders_iff.2 sj, hj⟩)
  exact no' e' he' p q⟩
theorem named : Named := fun _ _ _ _ _ key v x hx rd => ⟨⟨x, hx, key, v, rd, rfl⟩, x, hx, key, v, rd, fun _ => rfl⟩

theorem unexcused : Unexcused := fun bits => by
  obtain ⟨G, k, r, d, before, phase, w₀, w, key, s, y, τ, m, request, ks, ν, cz, img, made, drawn, sent, word, p, σ,
    ⟨ok, laid, -⟩, ⟨three, all, -, none⟩, -, -, ⟨-, pm, -⟩, -, -, -, -, -, ⟨acc, -⟩, ⟨no, ⟨x, hx, v, rd⟩, -⟩, -⟩ := MoulinMajority.signs bits
  have home (p : Party G) : G.committee p = key.committee := (mem_filter.1 (show p ∈ G.members key.committee from all ▸ mem_univ p)).2
  have dense := laid.dense key.committee
  rw [all, show #(univ : Finset (Party G)) = 3 from (card_fin _).trans three] at dense
  have pt (n) (h : n ∈ Icc 1 3) : ∃ p : Party G, G.point p = n := let ⟨p, _, e⟩ := mem_image.1 (dense ▸ h); ⟨p, e⟩
  obtain ⟨i, hi⟩ := pt 1 (by decide); obtain ⟨j, hj⟩ := pt 2 (by decide); obtain ⟨h, hh⟩ := pt 3 (by decide)
  have mono := (laid.ok.2 key.committee).1
  rw [all, coe_univ, strictMonoOn_univ] at mono
  let task (c : Bool) := encode [[], [if c then 4 else 2], [], [], counted [1, 2, 3], [], [0, 2]]
  have parts (c n) : part (task c) n = [[], [if c then 4 else 2], [], [], counted [1, 2, 3], [], [0, 2]].getD n [] := by
    rw [part, ByteMove.Run.Ideal.decode_short (by simp) (by cases c <;> decide)]; rfl
  have rng (a : Party G) : G.point a ∈ Icc 1 3 := dense ▸ mem_image_of_mem _ (mem_univ a)
  have listed : {a ∈ (univ : Finset (Party G)) | Fin.ofNat 256 (G.point a) ∈ (counted [1, 2, 3]).tail} = univ := filter_true_of_mem fun a _ => by
    obtain ⟨l, r⟩ := mem_Icc.1 (rng a)
    generalize G.point a = n at *
    interval_cases n <;> decide
  have cases' (a : Party G) : a = i ∨ a = j ∨ a = h := by
    obtain ⟨l, r⟩ := mem_Icc.1 (rng a)
    rw [← mono.injective.eq_iff, ← mono.injective.eq_iff (a := a), ← mono.injective.eq_iff (a := a)]; omega
  have ij : i < j := mono.lt_iff_lt.1 (by omega); have jh : j < h := mono.lt_iff_lt.1 (by omega)
  have keep (c) (p a : Party G) : a ∈ World.holders (⟨p, task c, some x, .ended, Option.none⟩ : Session G) ↔ c = false ∨ a ≠ h := by
    rw [holders_iff]; simp only [Signer, parts, home, all]
    erw [listed]
    cases c
    · simp
    · have below : {b ∈ (univ : Finset (Party G)) | b < h} = {i, j} := by
        ext b; rcases cases' b with rfl | rfl | rfl <;> simp [ij.trans jh, jh, jh.ne', (ij.trans jh).ne']
      have below' (a) (l : a ≤ j) : #{b ∈ (univ : Finset (Party G)) | b < a} < 2 := (card_le_card (t := {i}) fun b hb => by
        have := (mem_filter.1 hb).2.trans_le l
        rcases cases' b with rfl | rfl | rfl
        exacts [mem_singleton_self _, this.false.elim, (this.trans jh).false.elim]).trans_lt (by simp)
      refine ⟨fun ⟨_, c⟩ => .inr ?_, fun c => ⟨mem_univ _, fun _ => below' a ?_⟩⟩
      · rintro rfl
        have := c rfl; rw [below, card_pair ij.ne] at this; exact this.false
      · rcases cases' a with rfl | rfl | rfl
        exacts [ij.le, le_rfl, (c.elim nofun (· rfl)).elim]
  have valid : fixed (Tables.of k r d).ora (verify MoulinMajority.hash (key.pk ((Tables.of k r d).ora (.a key.rho))) (part request 2) σ) = .pure True := by
    rw [pm, fixed_ev _ (verify_noDraw ..)]
    rw [Correct.Accepted, KeyOnly.accepts, Hop.fixed_bind, fixed_ev _ (verify_noDraw ..), PMF.pure_bind, Hop.fixed_pure] at acc
    exact congrArg _ (eq_true ((pure_inj' acc).mpr trivial).1)
  have wins (c b) (l : List (Party G)) (a : Party G) (ha : c = false ∨ a ≠ h) (out : a ∉ l) : World.Won (Tables.of k r d)
      { w with signed := l.map fun p => (⟨p, task c, some x, .ended, Option.none⟩, request) } b (.forged no (part request 2) σ) :=
    ⟨x, hx, key, v, rd, valid, fun e he z _ _ each => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 he
      obtain ⟨e', he', pa, -⟩ := each a (mem_sdiff.2 ⟨(keep c p a).2 ha, by simp [none]⟩)
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he'
      exact (out (pa ▸ hq)).elim⟩
  have loses (c b) (l : List (Party G)) (hi : i ∈ l) (ins : ∀ a, c = false ∨ a ≠ h → a ∈ l) : ¬ World.Won (Tables.of k r d)
      { w with signed := l.map fun p => (⟨p, task c, some x, .ended, Option.none⟩, request) } b (.forged no (part request 2) σ) := by
    rintro ⟨x', hx', key', v', rd', -, un⟩
    cases hx.symm.trans hx'
    have := un (⟨i, task c, some x, .ended, Option.none⟩, request) (List.mem_map_of_mem hi) x rfl rfl fun a ha =>
      ⟨_, List.mem_map_of_mem (ins a ((keep c i a).1 (mem_sdiff.1 ha).1)), rfl, rfl⟩
    cases b
    exacts [this rfl, this key' v' rd' rfl]
  refine ⟨G, k, r, d, w, x, no, task, request, σ, h, i, j, ok, laid, three, none, hx, (ij.trans jh).ne', jh.ne', ij.ne, parts .., parts ..,
    fun c p a => holders_iff.symm.trans (keep c p a), fun b =>
    ⟨fun c => wins c b _ j (.inr jh.ne) (by simp [jh.ne, ij.ne']), wins _ b _ h (.inl rfl) (by simp [jh.ne', (ij.trans jh).ne']), loses _ b _ (by simp) fun a _ => ?_,
      loses _ b _ (by simp) fun a c => ?_⟩⟩ <;> rcases cases' a with rfl | rfl | rfl <;> simp_all
theorem whole : Whole := fun G X w ok h root => by
  obtain ⟨s, hs⟩ := not_not.1 fun n => h ⟨root, n⟩
  refine ⟨s, fun n hn x hx e => ?_⟩
  obtain ⟨key, v, rd, a, pass, b, c, d, -, all⟩ := hs n hn x hx e
  refine ⟨fun no _ at' => ⟨x, at', key, v, rd, a, b⟩, key, fun j => MoulinMajority.curve (G.f key.committee) c (G.point j), ⟨v, rd⟩, pass, fun S hS f => ⟨fun j hj => all j (hS hj), ?_⟩⟩
  rwa [MoulinMajority.Witness.Events.at_zero ok hS f fun _ _ => rfl]
end Refine.Moulin.Open
namespace Refine.MoulinMajority
/-- The game on the code hands each call to the code, within its stated limits, and keeps its records. -/
theorem hands : Refine.Moulin.Hands := Refine.Moulin.Open.hands
/-- A phase that one honest signer has not begun excuses nothing, and each half of a share wins. -/
theorem unsigned : Refine.Moulin.Unsigned ∧ Refine.Moulin.Named := ⟨Refine.Moulin.Open.unsigned, Refine.Moulin.Open.named⟩
/-- Control: starts by a helper and by some of the honest signers excuse nothing. -/
theorem unexcused : Refine.Moulin.Unexcused := Refine.Moulin.Open.unexcused
/-- What holds outside the event on key consistency. -/
theorem whole : Refine.Moulin.Whole := Refine.Moulin.Open.whole
end Refine.MoulinMajority
