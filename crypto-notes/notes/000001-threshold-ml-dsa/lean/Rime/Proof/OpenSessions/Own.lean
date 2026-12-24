import Rime.Proof.OpenSessions.Base
open Common.Hop
noncomputable section
namespace Rime.Sess
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {Q : Type} {R : Q → Type}
def Off.nums (o : Off ℓ) : List ℕ := List.range' o.no (2 * (ℓ.K + 4))
def Link.nums (s : Link ℓ W) : List ℕ := (s.offer.elim [] Off.nums) ++ s.other.elim [] fun k => k.1.no :: k.1.o.nums
def offers (s : State ℓ W) : ℕ := s.log.countP (·.2 matches .offer)
def commits (s : State ℓ W) : ℕ := s.log.countP (·.2 matches .commit)
structure State.Owns (s : State ℓ W) : Prop where
  nodup : ∀ l, (s.links l).nums.Nodup
  apart : ∀ l l', l ≠ l' → (s.links l).nums.Disjoint (s.links l').nums
  below : ∀ l, ∀ n ∈ (s.links l).nums, n < s.kept.next
  next : s.kept.next ≤ 2 * (ℓ.K + 4) * offers s + commits s
  offers : offers s ≤ W.qOff
  commits : commits s ≤ W.qC
  member : ∀ l k c, (s.links l).other = some (k, c) → l.1 ∈ k.S.1
structure Sim.Tame (m : Sim ℓ W R) : Prop where
  seeds : ∀ g i K, Leaves (·.2.next = K.next) (m.seeds g i K)
  close : ∀ st x n K, Leaves (·.2.next = K.next) (m.close st x n K)
  «show» : ∀ st n v K, Leaves (·.2.next = K.next) (m.show st n v K)
  renew : ∀ g i k c K, Leaves (fun r => r.2.next = K.next ∧ ∀ k' ∈ r.1, k'.o = k.o ∧ k'.S = k.S ∧ k'.no = k.no ∧
    k'.mask = k.mask ∧ k'.cm = k.cm ∧ k'.sw = k.sw) (m.renew g i k c K)
theorem owns_start (rho A ks vs) : (State.start rho A ks vs : State ℓ W).Owns :=
  ⟨fun _ => List.nodup_nil, fun _ _ _ => List.disjoint_nil_left _, fun _ _ h => absurd h List.not_mem_nil, Nat.zero_le _,
    Nat.zero_le _, Nat.zero_le _, fun _ _ _ h => nomatch h⟩
section Steps
variable {m : Sim ℓ W R} (hm : m.Tame) (C' : PieceSet (setting ℓ W)) (g : Group (setting ℓ W)) (a : Share (setting ℓ W)) {n : ℕ}
include hm
theorem Sim.Tame.closes (st x j) : Post (·.next = n) (m.close st x j) fun _ K => K.next = n :=
  fun K k => leaves_mono (hm.close st x j K) fun _ h => h.trans k
theorem Sim.Tame.shows (st j v) : Post (·.next = n) (m.show st j v) fun _ K => K.next = n :=
  fun K k => leaves_mono (hm.show st j v K) fun _ h => h.trans k
theorem offer_next : Post (·.next = n) (offer m g a) fun o K => o.no = n ∧ K.next = n + 2 * (ℓ.K + 4) := by
  refine Post.bind (P' := fun _ K => K.next = n) (fun K k => leaves_mono (hm.seeds _ _ K) fun _ h => h.trans k) fun s => ?_
  refine Post.bind (P' := fun no K => no = n ∧ K.next = n + 2 * (ℓ.K + 4)) (fun K k => ⟨k, congrArg (· + _) k⟩) fun no => ?_
  refine Post.bind (Post.each fun k => Post.bind (P' := fun _ K => no = n ∧ K.next = n + 2 * (ℓ.K + 4)) ?_ fun _ =>
    Post.bind (P' := fun _ K => no = n ∧ K.next = n + 2 * (ℓ.K + 4)) ?_ fun _ => Post.pure fun _ h => h) fun _ =>
    Post.bind (Post.look _ _ fun _ _ _ h => h) fun _ => Post.pure fun _ h => h
  all_goals exact fun K k => leaves_mono (hm.closes _ _ _ K k.2) fun _ h => ⟨k.1, h⟩
theorem commit_next (o salt S) : Post (·.next = n) (commit m C' g a o salt S) fun r K =>
    r.elim (K.next = n) fun k => k.o = o ∧ k.S = S ∧ k.no = n ∧ K.next = n + 1 := by
  refine Post.bind (Post.look _ _ fun _ _ _ h => h) fun _ => Post.bind (Post.each fun _ => Post.ask _ _) fun _ =>
    Post.bind (Post.up _) fun _ => Post.ite (fun _ => ?_) fun _ => Post.pure fun _ h => h
  refine Post.bind (P' := fun no K => no = n ∧ K.next = n + 1) (fun K k => ⟨k, congrArg (· + _) k⟩) fun no => ?_
  refine Post.ite (fun _ => Post.bind (P' := fun _ K => no = n ∧ K.next = n + 1) ?_ fun _ => Post.pure fun _ h => ⟨rfl, rfl, h⟩)
    fun _ => Post.bind (Post.look _ _ fun _ _ _ h => h) fun _ => Post.pure fun _ h => ⟨rfl, rfl, h⟩
  exact fun K k => leaves_mono (hm.closes _ _ _ K k.2) fun _ h => ⟨k.1, h⟩
theorem shows_next (k pick) : Post (·.next = n) (shows m C' g a k pick) fun _ K => K.next = n :=
  Post.ite (fun _ => Post.bind (hm.shows _ _ _) fun _ => Post.bind (Post.mapM fun _ _ => hm.shows _ _ _) fun _ =>
    Post.pure fun _ h => h) fun _ => Post.bind (Post.pure fun _ h => h) fun _ =>
    Post.bind (Post.mapM fun _ _ => hm.shows _ _ _) fun _ => Post.pure fun _ h => h
theorem outcomes_next (k c fl r) : Post (·.next = n) (outcomes m g a k c fl r) fun _ K => K.next = n := by
  refine Post.each fun j => ?_
  dsimp only; split
  · exact Post.pure fun _ h => h
  · exact Post.pure fun _ h => h
  · exact Post.map (hm.shows _ _ _)
  · exact Post.pure fun _ h => h
omit hm in
structure Moved (i : Parties ℓ) (room : Room) (s : Link ℓ W) (n : ℕ) (s' : Link ℓ W) (l : List (Note (setting ℓ W))) (n' : ℕ) : Prop where
  up : n ≤ n'
  nodup : s'.nums.Nodup
  from' : ∀ j ∈ s'.nums, j ∈ s.nums ∨ n ≤ j
  below : ∀ j ∈ s'.nums, j < n'
  next : n' ≤ n + 2 * (ℓ.K + 4) * l.countP (· matches .offer) + l.countP (· matches .commit)
  offers : l.countP (· matches .offer) ≤ room.offer.toNat
  commits : l.countP (· matches .commit) ≤ room.commit.toNat
  member : ∀ k c, s'.other = some (k, c) → i ∈ k.S.1
omit hm in
theorem Post.pull {α : Type} {c : Prop} {P : Kept ℓ W → Prop} {p : M ℓ W R α} {P'} (h : c → Post P p P') : Post (fun K => c ∧ P K) p P' :=
  fun K k => h k.1 K k.2
omit hm in
theorem Moved.less {i room n'} {s s' : Link ℓ W} {l} (e : n' = n) (nd : s.nums.Nodup) (lt : ∀ j ∈ s.nums, j < n)
    (sub : s'.nums.Sublist s.nums) (mem : ∀ k c, s'.other = some (k, c) → i ∈ k.S.1)
    (o : l.countP (· matches .offer) = 0) (c : l.countP (· matches .commit) ≤ room.commit.toNat) : Moved i room s n s' l n' :=
  ⟨e.ge, nd.sublist sub, fun _ h => .inl (sub.subset h), fun j h => e ▸ lt j (sub.subset h), by omega, by omega, c, mem⟩
theorem step_moved (room x) (s : Link ℓ W) (nd : s.nums.Nodup) (lt : ∀ j ∈ s.nums, j < n)
    (mem : ∀ k c, s.other = some (k, c) → a.i ∈ k.S.1) :
    Post (·.next = n) (step m C' g a room x s) fun r K => Moved a.i room s n r.1.2.1 r.1.2.2 K.next := by
  have same {b : Bool} {y : Option x.Rep} : Post (·.next = n) (pure ((y, s, []), b) : M ℓ W R _) fun r K =>
      Moved a.i room s n r.1.2.1 r.1.2.2 K.next := Post.pure fun K k => Moved.less k nd lt (.refl _) mem rfl (Nat.zero_le _)
  have gone {b : Bool} {y : Option x.Rep} {l} (o : l.countP (· matches .offer) = 0) (c : l.countP (· matches .commit) = 0) :
      Post (·.next = n) (pure ((y, { s with other := none }, l), b) : M ℓ W R _) fun r K =>
      Moved a.i room s n r.1.2.1 r.1.2.2 K.next := Post.pure fun K k => Moved.less k nd lt
        (by simp [Link.nums]) (fun _ _ h => nomatch h) o (c ▸ Nat.zero_le _)
  obtain ⟨so, st⟩ := s
  cases x with
  | offer =>
    refine Post.ite (fun h => Post.bind (offer_next hm g a) fun o => Post.pure fun K k => ?_) fun _ => same
    obtain ⟨rfl, h⟩ := h
    simp only [Link.nums, Option.elim, List.nil_append] at nd lt
    refine ⟨by omega, ?_, ?_, ?_, by simp [k.2], by simp [h], by simp, mem⟩ <;>
      simp only [Link.nums, Option.elim, Off.nums, List.nodup_append, List.mem_append, List.mem_range'_1, List.nil_append, k.1, k.2]
    · exact ⟨List.nodup_range', nd, fun x hx y hy => by have := lt y hy; omega⟩
    · rintro j (h | h) <;> [omega; exact .inl h]
    · rintro j (h | h) <;> [omega; (have := lt j h; omega)]
  | commit u salt S =>
    rcases so with _ | o
    · exact same
    refine Post.ite (fun h => Post.bind (commit_next hm C' g a o salt S) fun r => ?_) fun _ => same
    rcases r with _ | k
    · exact Post.pure fun K k => Moved.less k nd lt (by simp [Link.nums]) mem rfl (by simp [h.2.2.2])
    refine Post.pull fun ko => Post.pull fun kS => Post.pull fun kn => Post.bind (offer_next hm g a) fun o' => Post.pure fun K k => ?_
    simp only [Link.nums, Option.elim, List.nodup_append, List.mem_append] at nd lt
    have lo : ∀ j ∈ o.nums, j < n := fun j hj => lt j (.inl hj)
    refine ⟨by omega, ?_, ?_, ?_, by simp [k.2]; omega, by simp [h.2.2.1], by simp [h.2.2.2], ?_⟩
    · simp only [Link.nums, Option.elim, List.nodup_append, List.nodup_cons, List.mem_cons, ko, kn]
      refine ⟨List.nodup_range', ⟨fun h => by have := lo _ h; omega, nd.1⟩, fun x hx y hy => ?_⟩
      simp only [Off.nums, List.mem_range'_1, k.1] at hx
      rcases hy with rfl | hy <;> [omega; (have := lo y hy; omega)]
    · simp only [Link.nums, Option.elim, List.mem_append, List.mem_cons, ko, kn]
      rintro j (h | rfl | h)
      · simp only [Off.nums, List.mem_range'_1, k.1] at h; omega
      · exact .inr le_rfl
      · exact .inl (.inl h)
    · simp only [Link.nums, Option.elim, List.mem_append, List.mem_cons, ko, kn]
      rintro j (h | rfl | h)
      · simp only [Off.nums, List.mem_range'_1, k.1] at h; omega
      · omega
      · have := lo j h; omega
    · rintro _ _ ⟨⟩; exact kS ▸ h.2.1
  | reveal u pick cms sealed ctx M' =>
    rcases st with _ | ⟨k, _ | c⟩ <;> [exact same; skip; exact same]
    refine Post.ite (fun _ => Post.ite (fun _ => Post.bind (Post.muOf _ _ _ fun _ _ _ h => h) fun mu =>
      Post.bind (Post.look _ _ fun _ _ _ h => h) fun ct => Post.ite (fun _ => Post.bind (Post.up _) fun sig => ?_)
        fun _ => gone rfl rfl) fun _ => gone rfl rfl) fun _ => same
    rcases sig with _ | sig
    · exact gone rfl rfl
    have rest (c : Cont ℓ) (r : Option (Tok ℓ W)) : Post (fun K => (∀ k' ∈ r, k'.o = k.o ∧ k'.S = k.S ∧ k'.no = k.no) ∧ K.next = n)
        (match r with
          | some k => do
            let r ← shows m C' g a k pick
            pure ((some (r.1, r.2, sig), (⟨so, some (k, some c)⟩ : Link ℓ W), [Note.bind k.S ct (format ctx M')]), false)
          | none => pure ((none, ⟨so, none⟩, []), true) :
            M ℓ W R ((Option (Req.reveal u pick cms sealed ctx M' : Req ℓ W).Rep × Link ℓ W × List (Note (setting ℓ W))) × Bool))
        fun r K => Moved a.i room ⟨so, some (k, none)⟩ n r.1.2.1 r.1.2.2 K.next := by
      rcases r with _ | k'
      · exact (gone rfl rfl).mono (fun _ h => h.2) fun _ _ h => h
      refine Post.pull fun hK => Post.bind (shows_next hm C' g a k' pick) fun _ => Post.pure fun K hk => ?_
      obtain ⟨e1, e2, e3⟩ := hK k' rfl
      exact Moved.less hk nd lt (by simp [Link.nums, e1, e3])
        (by rintro _ _ ⟨⟩; exact e2 ▸ mem k none rfl) rfl (Nat.zero_le _)
    refine Post.ite (fun _ => Post.bind (fun K hK => leaves_mono (hm.renew _ _ _ _ K) fun r h =>
      ⟨fun k' e => let ⟨x, y, z, _⟩ := h.2 k' e; ⟨x, y, z⟩, h.1.trans hK⟩) (rest _)) fun _ =>
      Post.bind (Post.pure fun K hK => ⟨by rintro _ ⟨⟩; exact ⟨rfl, rfl, rfl⟩, hK⟩) (rest _)
  | sign u sd sig =>
    rcases st with _ | ⟨k, _ | c⟩ <;> [exact same; exact same; skip]
    refine Post.ite (fun _ => Post.bind (Post.each fun _ => Post.ite (fun _ => Post.look _ _ fun _ _ _ h => h)
      fun _ => Post.pure fun _ h => h) fun o => Post.ite (fun _ => Post.bind (P' := fun _ K => K.next = n) (fun _ h => h) fun _ =>
        Post.bind (Post.each fun _ => Post.ask _ _) fun _ => Post.bind (Post.up _) fun _ => Post.ite
          (fun _ => Post.bind (outcomes_next hm g a _ _ _ _) fun _ => gone rfl rfl) fun _ => gone rfl rfl)
        fun _ => gone rfl rfl) fun _ => same
end Steps
theorem room_offer (s : State ℓ W) (gid) : (room (G := setting ℓ W) (s.log.map (gid, ·)) gid).offer = decide (offers s < W.qOff) := by
  simp only [room, offers, List.countP_map]; congr 3; funext ⟨_, x⟩; cases x <;> rfl
theorem under_map (l : List (Parties ℓ × Note (setting ℓ W))) (gid : Dig) : under (G := setting ℓ W) (l.map (gid, ·)) gid = l := by
  simp [under, List.filter_map, Function.comp_def]
theorem room_commit (s : State ℓ W) (gid) : (room (G := setting ℓ W) (s.log.map (gid, ·)) gid).commit = decide (commits s < W.qC) := by
  simp only [room, commits, under_map]; congr 3; funext ⟨_, x⟩; cases x <;> rfl
theorem owns_answer {m : Sim ℓ W R} (hm : m.Tame) (C' x) {s : State ℓ W} (h : s.Owns) :
    Leaves (·.2.Owns) (answer m C' x s) := by
  have keep {t : State ℓ W} (e : t.links = s.links) (e' : t.log = s.log) (e'' : t.kept.next = s.kept.next) : t.Owns :=
    ⟨e ▸ h.nodup, e ▸ h.apart, by rw [e, e'']; exact h.below, by simp only [offers, commits, e', e'']; exact h.next,
      by simp only [offers, e']; exact h.offers, by simp only [commits, e']; exact h.commits, e ▸ h.member⟩
  cases x with
  | s x => exact leaves_map _ fun _ => h
  | f y => exact leaves_map _ fun _ => h
  | tries => simp only [answer]; split <;> [exact leaves_map _ fun _ => keep rfl rfl rfl; exact h]
  | deal img => simp only [answer]; split <;> [exact leaves_map _ fun _ => keep rfl rfl rfl; exact h]
  | load i E k =>
    simp only [answer]; split <;> [skip; exact h]
    split <;> [skip; exact h]
    split_ifs <;> first
      | exact keep rfl rfl rfl
      | (refine leaves_bind (leaves_true _) fun _ _ => ?_
         show State.Owns (Prod.snd (ite _ _ _)); split <;> exact keep rfl rfl rfl)
  | name gid vs =>
    show State.Owns _; simp only; split <;> [skip; exact h]
    split <;> [exact keep rfl rfl rfl; exact h]
  | request i l free x =>
    simp only [answer]; split <;> [skip; exact h]
    rename_i g E _ _
    refine leaves_fmap (leaves_mono (step_moved hm C' g ⟨i, s.ks i, E⟩ _ x _ (h.nodup _) (h.below _) (h.member (i, l)) _ rfl)
      fun r mv => ?_)
    have o1 := mv.offers; have o2 := mv.commits; have nx := mv.next; have hn := h.next; have up := mv.up
    simp only [room_offer, room_commit] at o1 o2
    have co : offers { s with log := r.1.1.2.2.map (i, ·) ++ s.log } = r.1.1.2.2.countP (· matches .offer) + offers s := by
      simp only [offers, List.countP_append, List.countP_map]; rfl
    have cc : commits { s with log := r.1.1.2.2.map (i, ·) ++ s.log } = r.1.1.2.2.countP (· matches .commit) + commits s := by
      simp only [commits, List.countP_append, List.countP_map]; rfl
    generalize r.1.1.2.2.countP (· matches .offer) = a at o1 nx co
    generalize r.1.1.2.2.countP (· matches .commit) = b at o2 nx cc
    have other (l') (ne : l' ≠ (i, l)) : r.1.1.2.1.nums.Disjoint (s.links l').nums := fun j a b =>
      (mv.from' j a).elim (fun c => h.apart _ _ ne b c) fun c => by have := h.below _ j b; omega
    refine ⟨fun l' => ?_, fun l₁ l₂ ne => ?_, fun l' j => ?_, ?_, ?_, ?_, fun l' k c => ?_⟩
    · by_cases e : l' = (i, l) <;> [simpa [e] using mv.nodup; simpa [e] using h.nodup l']
    · by_cases e : l₁ = (i, l) <;> by_cases e' : l₂ = (i, l)
      · exact absurd (e.trans e'.symm) ne
      · simpa [e, e'] using other l₂ e'
      · simpa [e, e'] using (other l₁ e).symm
      · simpa [e, e'] using h.apart _ _ ne
    · by_cases e : l' = (i, l)
      · simpa [e] using mv.below j
      · simp only [ne_eq, e, not_false_eq_true, update_of_ne]; intro b; have := h.below _ j b; omega
    · refine le_trans ?_ (le_of_eq (congrArg₂ (2 * (ℓ.K + 4) * · + ·) co cc).symm); rw [Nat.mul_add]
      show r.2.next ≤ _; omega
    · refine (le_of_eq co).trans ?_; have := h.offers
      by_cases e : offers s < W.qOff <;> cases free <;> simp [e] at o1 <;> omega
    · refine (le_of_eq cc).trans ?_; have := h.commits
      by_cases e : commits s < W.qC <;> simp [e] at o2 <;> omega
    · by_cases e : l' = (i, l)
      · subst e; simpa using mv.member k c
      · simpa [e] using h.member l' k c
end Rime.Sess
