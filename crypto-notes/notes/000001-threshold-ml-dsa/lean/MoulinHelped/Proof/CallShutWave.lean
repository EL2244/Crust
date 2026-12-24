import MoulinHelped.Proof.CallShutMates
import MoulinHelped.Proof.Fast.CallShutOpen
open MoulinHelped.Fast
noncomputable section
namespace MoulinHelped.ByteBlame.Road.Cells
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch MoulinHelped.Linking.Core MoulinHelped.Byte
open Moulin.Engine (nth)
variable {G : Setup} {g : Fix'} {k : Kit G} {s : Wires G} {σ : Mach G} {l : Link G}

theorem counted_tail (L : List ℕ) : (counted L).tail = L.map (Fin.ofNat 256) := by
  have (L : List ℕ) : L.flatMap (le 1) = L.map (Fin.ofNat 256) := by
    induction L with
    | nil => rfl
    | cons x L ih => rw [List.flatMap_cons, ih]; simp [le]
  rw [counted, this]; rfl
theorem counted_length (L : List ℕ) : (counted L).length = L.length + 1 := by
  have := congrArg List.length (counted_tail L)
  simp only [counted, List.length_tail, List.length_append, le_length, List.length_map] at this ⊢; omega
theorem seats_counted (ok : G.Ok) {S : List (Party G)} {ρ} (h : S.toFinset ⊆ G.members ρ) : seatsOf ρ (counted (S.map G.point)) = S.toFinset := by
  ext i
  simp only [seatsOf, counted_tail, mem_filter, List.contains_iff_mem, List.map_map, List.mem_map, Function.comp, List.mem_toFinset]
  refine ⟨fun ⟨a, j, m, e⟩ => ?_, fun m => ⟨h (List.mem_toFinset.2 m), i, m, rfl⟩⟩
  have := congrArg Fin.val e
  have b := (ok.1 i).2; have c := (ok.1 j).2
  simp only [Fin.val_ofNat] at this
  rwa [← (ok.2 ρ).1.injOn (h (List.mem_toFinset.2 m)) a (by omega)]
theorem keepers_counted {P : Finset ℕ} (hP : ∀ p ∈ P, p < 256) : ((counted (P.sort (· ≤ ·))).tail.map (·.val)).toFinset = P := by
  rw [counted_tail, List.map_map]
  ext p
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_sort, Function.comp, Fin.val_ofNat]
  constructor
  · rintro ⟨q, hq, rfl⟩; rwa [Nat.mod_eq_of_lt (hP q hq)]
  · intro hp; exact ⟨p, hp, Nat.mod_eq_of_lt (hP p hp)⟩
theorem _root_.MoulinHelped.ByteBlame.Road.opened : Opened := fun G k g ok _ z l S ρ K roster name y gd m n0 _ sub mem hK e => by
  have M : Made k z.1 (view z.2) (stat l) := by
    have r := (gd.1.2 l m).2
    rcases e : l.runBelow with c | c
    · exact (made_early gd m e).2
    · rw [e] at r; obtain ⟨_, -, -, -, -, -, v, -⟩ := r; have := Pure.passAt_pos (t := l.task); omega
  obtain ⟨len, v, kind, K', y', seats, name', more, ρ', e', -, rd⟩ := M.reads
  have eq : l.parts = _ := encode_inj _ _ (Pure.big (len.trans (by norm_num))) e
  refine ⟨eq, ?_⟩
  have e2 := (show l.parts = _ from e').symm.trans eq
  simp only [taskOf, List.cons_append, List.nil_append, List.cons.injEq] at e2
  obtain ⟨-, k1, k2, -, rfl, rfl, rfl⟩ := e2
  have kv : kind.val = if K.slots = 0 then 2 else 4 := by rw [(List.cons.inj k1).1]; split_ifs <;> rfl
  have Kv : K'.val = K.attempts := by rw [(List.cons.inj k2).1]; simp; omega
  have seat := (mem_sdiff.1 M.seat).1
  change l.party ∈ l.task.parties ∪ l.task.receivers at seat
  change match l.task with | .keygen _ => _ | .batch .. => _ | .reshare .. => _ at rd
  rcases ht : l.task with _ | ⟨S', key, K₀⟩ | _ <;> rw [ht] at rd seat
  · have := kv.symm.trans rd.1; split_ifs at this <;> omega
  · obtain ⟨-, rfl, tr, held, h, ⟨T, hT, e₃⟩, kh⟩ := rd
    have : ρ' = ρ := by
      have a : l.party ∈ G.members ρ' := (mem_filter.1 ((mem_union.1 seat).resolve_right (notMem_empty _))).1
      exact (Pure.mem_on.1 a).symm.trans (Pure.mem_on.1 (sub (List.mem_toFinset.2 mem)))
    subst this
    obtain ⟨K, a, b, P⟩ := K
    obtain ⟨K₀, a₀, b₀, P₀⟩ := K₀
    dsimp only at *
    obtain ⟨rfl, rfl, rfl, rfl⟩ : a₀ = a ∧ b₀ = b ∧ h = y ∧ T = counted (P.sort (· ≤ ·)) := by
      split_ifs at e₃ with c <;> rcases e₃ with ⟨e1, e2, e3⟩ | ⟨a', b', -, e1, e2, e3⟩ <;> simp [le] at e3
      · exact ⟨e1.trans c.symm, e2.trans (hK.2.2.2.1 c).symm, e3.2.symm, e3.1.symm⟩
      · obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := e3
        exact ⟨e1.trans (Nat.mod_eq_of_lt hK.2.1), e2.trans (Nat.mod_eq_of_lt hK.2.2.1), rfl, rfl⟩
    subst hT
    exact ⟨key, by rw [seats_counted ok.1 sub, tr, Kv, keepers_counted hK.2.2.2.2], held, kh⟩
  · have := kv.symm.trans rd.1; split_ifs at this <;> omega
theorem put_wave (ok : k.Ok) (L : Lawful g) (C : Clean (sh σ)) {c b} (hc : c < s.links.length) (F : l.fields = [.echo "sign" l.task.partyList l.task.partyList])
    (m : l.party ∈ l.task.partyList) (arm : ∀ j ∈ l.task.partyList.erase l.party, j ∉ G.corrupt → ∃ c, pairOf (sh σ) l j = some (.inl c)) :
    Tr k g (l.put c (.sent b)) s σ fun y s' σ' => s'.links = s.links.set c (putLink l b) ∧ σ'.1.1 = σ.1.1 ∧ Put g l c (.sent b) y (s', σ') := by
  simp only [Link.put, Link.message]
  refine tr_modify ?_
  rw [F, List.filter_cons_of_pos (by exact decide_eq_true m), List.filter_nil, List.mapM_cons, List.mapM_nil]
  let e := pack ((Field.echo "sign" l.task.partyList l.task.partyList).entry l.task l.party) (b.entry l.party)
  refine Tr.mono (sure_map (R := fun y σ' => σ'.1.1 = σ.1.1 ∧ ∃ p, Wrote g (sh σ') l b p ∧ y = flat p)
    (sure_then (sure_then (P := fun x σ' => x = e ∧ σ' = σ) (sure_pure ⟨rfl, rfl⟩) fun x σ₁ u => ?_) fun _ _ u => sure_pure u)) ?_
  · obtain ⟨rfl, rfl⟩ := u
    refine sure_map (Sure.mono (sure_mapM (Tagged g · l "sign" fun _ => e) (fun _ _ _ _ h u => u.later h) _ C fun j mj σ₂ o =>
      sure_down fun τ σ₃ st => ?_) fun τ σ₂ u => ⟨u.1.z, [(.echo "sign" l.task.partyList l.task.partyList, e :: τ)], ⟨F.symm, fun x mx => ?_⟩, by simp [flat]⟩)
    · obtain ⟨a, b⟩ := vaulted G k g ok L _ _ _ _ st o.clean
      obtain ⟨c1, c2⟩ := shutStep G k g ok L _ _ _ _ st o.clean
      refine ⟨⟨(st.does ok).1.1, c1, c2⟩, a, fun h => ?_⟩
      obtain ⟨c, hc⟩ := arm j mj h
      have p := get_of_prefix o.later.pairs hc
      exact ⟨c, get_of_prefix c2.pairs p, b c p⟩
    · cases List.mem_singleton.1 mx
      rw [if_pos (show l.party ∈ Field.senders l.task (.echo "sign" l.task.partyList l.task.partyList) from m)]
      exact ⟨τ, rfl, u.2⟩
  · rintro _ _ σ' ⟨y, rfl, rfl, u1, p, u2, rfl⟩
    have e' : (s.links.set c { l with last := b, isOpen := !([Field.echo "sign" l.task.partyList l.task.partyList].any fun
        | .echo name _ to' .. => l.party ∉ to' ∧ (l.task.slots = 0 ∨ name = "locked") | .toCoordinator .. => l.attempts ≠ 0 | _ => false) }) = s.links.set c (putLink l b) := by rw [putLink, F]; rfl
    exact ⟨e', u1, (congrArg (·[c]?) e').trans (List.getElem?_set_self hc), p, u2, rfl⟩
theorem _root_.MoulinHelped.ByteBlame.Road.waved : Waved := fun G k g ok L c z y z' l e ts msg short gd hl b at' low rise h => by
  have m := List.mem_of_getElem? hl
  have rides := (gd.1.2 l m).2
  rw [at'] at rides
  obtain ⟨a, -, -, snap, ⟨-, -, nb, ch⟩, -⟩ := rides
  have rl : l.sid.length = 64 := Pure.hashed_length gd.1.1 (Pure.chain_base ch).2
  have arm := (armed_of gd.1.1 snap).2
  have M := snap.here gd.1.1
  have new : l.task.receivers = ∅ := by
    obtain ⟨-, bt⟩ := b
    rcases ht : l.task with _ | _ | _ <;> rw [ht] at bt <;> first | rfl | cases bt
  have seat : l.party ∈ l.task.partyList := Keep.mem_olds.2 (by simpa [new] using (mem_sdiff.1 M.2).1)
  have tl : ts.length ≤ 32 := by simpa using (List.Nodup.map_on (f := Fin.ofNat 32) (fun x mx y my e => by
    have := congrArg Fin.val e; have := low x mx; have := low y my; simp only [Fin.val_ofNat] at *; omega) rise.nodup).length_le_card
  generalize hK : le 1 (if short then 1 else 2) = kind at h ⊢
  suffices u : Tr k g (act k (.sign c (encode [l.sid, counted ts, msg, kind]))) z.1 z.2 fun y s' σ' => (y = none ∧ s'.links = z.1.links) ∨
      ∃ b, (if short then ∃ x, Keep.Moves g (.fastSign e ts msg x) z.2.1.1 (.sent b) σ'.1.1
        else Keep.Moves g (.move (.online (.sign e ts msg))) z.2.1.1 (.sent b) σ'.1.1) ∧ s'.links.length = z.1.links.length + 1 ∧
        s'.links[c]? = some l ∧
        Put g { l with runBelow := .inr (lt z.2).runs.length, digest := hashOf g "sign" [l.digest, counted ts, msg, kind],
                       start := l.n, attempts := ts.length, live := 0,
                       picks := if short then (counted ts).tail else [], fast := short } z.1.links.length (.sent b) y (s', σ') from
    u _ _ _ h
  simp only [act]
  refine tr_get ?_
  simp only [hl, at']
  split
  swap
  · exact tr_fail (.inl ⟨rfl, rfl⟩)
  rename_i rid ts' msg' kind' e' he
  obtain ⟨hd, he'⟩ := Prod.mk.inj he
  cases he'
  have enc := decode_sound _ _ hd
  refine tr_need (fun _ => .inl ⟨rfl, rfl⟩) fun ⟨r1, r2, r3, r4, r5⟩ => ?_
  subst r1
  have l5 := (Finset.mem_Icc.1 r5).2
  obtain ⟨rfl, e₂⟩ := Pure.enc_cons (a := ts') (a' := counted ts) (by
    rw [r2]; show _ < _; rw [counted_length, List.length_map]; omega) (by show _ < _; rw [counted_length]; omega)
    (Pure.enc_cons (Pure.small_of rl) (Pure.small_of rl) enc).2
  obtain ⟨em, ek⟩ := CallWalk.enc_last (by rw [← hK]; rfl) e₂
  subst msg'
  have kd : kind' = .ofNat 256 (if short then 1 else 2) := by
    have := ek.trans hK.symm; simp only [le, List.range_one, List.map_cons, List.map_nil, List.cons.injEq, and_true] at this
    rw [this]; simp
  have sk : decide (kind' = 1) = short := by cases short <;> rw [kd] <;> decide
  have back : (counted ts).tail.map (·.val) = ts := by
    rw [counted_tail, List.map_map]
    exact (List.map_congr_left fun x mx => by have := low x mx; simp only [Function.comp, Fin.val_ofNat, id]; omega).trans (List.map_id _)
  have len : (counted ts).tail.length = ts.length := by rw [counted_tail, List.length_map]
  have on {x y σ σ'} (o : On g z.2 σ) (st : Step k g x σ y σ') : Clean (sh σ') ∧ Later g (sh z.2) (sh σ') :=
    let u := shutStep G k g ok L _ _ _ _ st o.clean; ⟨u.1, o.later.trans u.2⟩
  refine tr_then (sure_down (x := .look) (P := fun y σ₁ => On g z.2 σ₁ ∧ y.1.length = (lt z.2).runs.length) fun y σ₁ st => ?_) fun y σ₁ ⟨o₁, y₁⟩ => ?_
  · have d := (st.does ok).1
    exact ⟨⟨congrArg (·.1) d.1, (on (.refl gd.2.2) st).1, (on (.refl gd.2.2) st).2⟩, by rw [d.2]; exact List.length_map _⟩
  refine tr_then (sure_down (P := fun d σ₂ => On g z.2 σ₂ ∧ d = hashOf g "sign" [l.digest, counted ts, msg, kind]) fun d σ₂ st => ?_)
    fun d σ₂ ⟨o₂, hd'⟩ => ?_
  · have d := (st.does ok).1
    have u := shutStep G k g ok L _ _ _ _ st o₁.clean
    exact ⟨⟨d.1.trans o₁.z, u.1, o₁.later.trans u.2⟩, by rw [← ek]; exact d.2.1.2⟩
  rw [back, len, hd', y₁, sk]
  rw [len] at r5
  have ne : ts ≠ [] := fun e => by rw [e] at r5; simp at r5
  have one : 1 ≤ l.n := by obtain ⟨a, -, -, -, ⟨-, n, -⟩, -⟩ := (by have := (gd.1.2 l m).2; rwa [at'] at this); exact n.1
  have lt' := (List.getElem?_eq_some_iff.1 hl).1
  by_cases hk : kind' = 1
  · rw [if_pos hk]
    have hs : short = true := by rw [← sk, hk]; rfl
    subst hs
    refine tr_then (sure_down (P := fun x σ₃ => (∃ v, Keep.Moves g (.fastSign e ts msg v) z.2.1.1 x σ₃.1.1) ∧ Clean (sh σ₃) ∧ Later g (sh z.2) (sh σ₃))
      fun x σ₃ st => ⟨o₂.z ▸ (st.does ok).1.2, on o₂ st⟩) fun x σ₃ ⟨mv, c₃, l₃⟩ => ?_
    split
    swap
    · exact tr_fail (.inl ⟨rfl, rfl⟩)
    rename_i b' _
    refine tr_set ?_
    refine Tr.mono (CallWalk.put_sum (T := l.task.signers.sort (· ≤ ·)) (f := [(true, 1536 * ts.length)]) (by simp) ?_ new) fun y s' σ' ⟨u1, u2, u3⟩ =>
      .inr ⟨b', by rw [if_pos rfl, u2]; exact mv, by simp [u1], ?_, by rw [if_pos hk] at u3; exact u3⟩
    · simp [Link.fields, List.length_eq_zero_iff, ne, fastRounds]
    · rw [u1, List.getElem?_set_ne (by omega), List.getElem?_append_left lt', hl]
  · rw [if_neg hk]
    have hs : short = false := by rw [← sk]; simp [hk]
    subst hs
    refine tr_then (sure_down (P := fun x σ₃ => Keep.Moves g (.move (.online (.sign e ts msg))) z.2.1.1 x σ₃.1.1 ∧ Clean (sh σ₃) ∧
      Later g (sh z.2) (sh σ₃)) fun x σ₃ st => ⟨o₂.z ▸ (st.does ok).1.2, on o₂ st⟩) fun x σ₃ ⟨mv, c₃, l₃⟩ => ?_
    split
    swap
    · exact tr_fail (.inl ⟨rfl, rfl⟩)
    rename_i b' _
    refine tr_set ?_
    refine Tr.mono (put_wave ok L c₃ (by simp) ?_ seat fun j mj h => ?_) fun y s' σ' ⟨u1, u2, u3⟩ =>
      .inr ⟨b', by rw [if_neg (by simp), u2]; exact mv, by simp [u1], ?_, by rw [if_neg hk] at u3; exact u3⟩
    · simp [Link.fields, List.length_eq_zero_iff, ne, onlineRounds]
    · exact ((arm one).2 j (by unfold others; rw [Task.receiverList, new, sort_empty, List.append_nil]; exact mj) h).imp
        fun _ => get_of_prefix l₃.pairs
    · rw [u1, List.getElem?_set_ne (by omega), List.getElem?_append_left lt', hl]
end MoulinHelped.ByteBlame.Road.Cells
