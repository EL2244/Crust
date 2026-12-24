import MoulinMajority.Adaptive.OnBytes.Counted.Proof.VaultStep
/-! # Aborts and audits -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Safe
attribute [local instance] Bad.none
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open scoped ENNReal MoulinMajority.Counted.Programs.Safe
variable {G : Setup} (k : Kit G) (ideal : Bool) {B : ℕ}

section
variable {E : Library} {v : Val} {β π : ℕ} {δ φ} {l : Link G} {c₁ c₂ c₃ : Code} {m₁ m₂ m₃ : ℕ} [Lends E G k β π]
theorem exSeeds {cs d} (h₁ : Ev E v l (link β) c₁ m₁) (h₂ : Ev E v cs (many (upto 63) 64) c₂ m₂)
    (h₃ : Ev E v d (fun d w => ideal → diths d w) c₃ m₃) : Cost.Ex E δ (lowPort G β φ B ideal) v (l.discloseSeeds ideal cs d) (sized (64 * 520 + 2))
      (.comp (seeds_made k ideal).code (.pair (.pair c₁ c₂) c₃)) (m₁ + m₂ + 1 + m₃ + 1 + (2 ^ 36 + 2 ^ 28 + 192 * π + 64 * φ.show) + 1) :=
  Ex.from ((h₁.two h₂).two h₃) (by
    rintro _ ⟨_, _, rfl, ⟨_, _, rfl, p, q⟩, r⟩; exact (seeds_made k ideal).spec E β π δ φ B l cs d _ _ _ p q r)
theorem exKeys {y} (h₁ : Ev E v l (link β) c₁ m₁) (h₂ : Ev E v y (fun y w => ideal → table arcs y w) c₂ m₂) (e : l.party ∈ seats l.task) :
    Cost.Ex E δ (lowPort G β φ B ideal) v (l.discloseKeys ideal y) (sized (255 * 520 + 2)) (.comp (keys_made k ideal).code (.pair c₁ c₂))
                  (m₁ + m₂ + 1 + (56300000000000 + 155046 * π + 255 * φ.show) + 1) :=
  Ex.from (h₁.two h₂) (by rintro _ ⟨_, _, rfl, p, q⟩; exact (keys_made k ideal).spec E β π δ φ B l y _ _ p e q)
end
def shownParts : Response G → (Party G → PairStreams × PairStreams) × (ℕ → Pair) | .disclosed y d => (y, d) | _ => 0
def Shows (y : Response G) : Prop := ∃ x d, y = .disclosed x d
theorem stop_reply {e : ℕ} {y : Response G} {w : Val} (h : bareReply B ideal (.move (.abort e)) y w) : w.fst.size ≤ 3 ∧ (w.fst = num 3 ↔ Shows y) ∧
    (Shows y → ideal → table arcs (shownParts y).1 w.snd.fst ∧ diths (shownParts y).2 w.snd.snd) := by
  cases ideal
  · exact ⟨h.1, h.2.trans (by cases y <;> simp [Shows]), fun _ => nofun⟩
  · cases y with
    | quiet => obtain rfl : w = _ := h; exact ⟨by decide, by simp [Shows, tuple, Val.fst], nofun⟩
    | sent | complaint => exact ⟨h.1 ▸ by decide, by simp [Shows, h.1], nofun⟩
    | disclosed => exact ⟨h.1 ▸ by decide, by simp [Shows, h.1], fun _ _ => ⟨h.2.1.1, h.2.2⟩⟩
section
variable {E : Library} {v w : Val} {e : ℕ} {y : Response G} (h : bareReply B ideal (.move (.abort e)) y w)
include h
theorem evShows : Ev E (pair v w) (Shows y) (sized 2) (ap .eq (.comp .fst .snd) (.num 3)) 14 := by
  obtain ⟨p, q, -⟩ := stop_reply ideal h
  refine ⟨num (if w.fst = num 3 then 1 else 0), 3 + 3 + 1 + (w.fst.size + 3) + 1, rfl, ⟨by simp only [q]; rfl, ?_⟩, by omega⟩
  split_ifs <;> decide
theorem evShownKeys (s : Shows y) {u : Val} : Ev E (pair (pair v w) u) (shownParts y).1 (fun x t => ideal → table arcs x t)
    (.comp .fst (.comp .snd (.comp .snd .fst))) 7 := ⟨w.snd.fst, 7, rfl, fun i => ((stop_reply ideal h).2.2 s i).1, le_rfl⟩
theorem evShownDiths (s : Shows y) : Ev E (pair v w) (shownParts y).2 (fun x t => ideal → diths x t) (.comp .snd (.comp .snd .snd)) 5 :=
  ⟨w.snd.snd, 5, rfl, fun i => ((stop_reply ideal h).2.2 s i).2, le_rfl⟩
end
def stopped (l : Link G) (e : ℕ) : Low G (Option Bytes) := bare (.move (.abort e)) >>= fun y =>
  if Shows y then (fun x y => some (x ++ y)) <$> l.discloseSeeds ideal (List.range l.seeds.length) (shownParts y).2 <*>
    l.discloseKeys ideal (shownParts y).1 else pure none
theorem stop_made : Made (2 ^ 17) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ B (l : Link G) w, vaultCall β (.abort l) w →
    Cost.Ex E δ (lowPort G β φ B ideal) w (Vault.answer ideal (.abort l)) (maybe (sized (2 ^ 18))) c (moved π φ) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ B l w hw => ?_, ?_⟩
  · obtain ⟨a, rfl, ha⟩ : ∃ a, w = pair (num 6) a ∧ link β l a := ⟨_, tagged hw.1, hw.2⟩
    have : Has (link β) l a := ⟨ha⟩
    have len : l.seeds.length ≤ 64 := (Ev.want (E := E) (v := a) (e := l.seeds) (r := many cnt 64)).long
    apply exLe
    · apply exAs (l.runBelow.elim (stopped ideal l) fun _ => pure none)
      · rw [Vault.answer]
        cases l.runBelow
        · exact congrArg (Prog.bind _) (funext fun y => by cases y <;> simp [Shows, shownParts])
        · rfl
      apply Ex.caseSum (Sum.elim (stopped ideal l) fun _ => pure none) (evSide Ev.want)
      · intro e
        dsimp only [Sum.elim_inl, stopped]
        apply exBind (exLe (n' := 600 + φ.move) (exBare (G := G) (ideal := ideal) (x := .move (.abort e.a)) 3 400 ((evTag 3).two (ev_snd e.ok.1)) (by
          rintro _ ⟨_, _, rfl, rfl, p⟩; exact ⟨⟨⟨rfl, p⟩, nofun⟩, rfl, by have := p.2; norm_num only [Val.size, size_lit]; omega⟩))
          (by norm_num only [size_lit, beneathPort, port, moveFee]; omega))
        intro y
        apply exIte (evShows ideal y.ok)
        · intro s
          apply exSeq (exSeeds k ideal Ev.want ((Ev.want (r := many (sized (wd 64)) 64)).as fun _ p => (many_imp p fun x hx _ q =>
            ⟨q.1, by have := List.mem_range.1 hx; omega⟩).le p.1) (evShownDiths ideal y.ok s))
            fun _ => exKeys k ideal Ev.want (evShownKeys ideal y.ok s) ((link_seat ha).2 e.ok.2)
          exact fun x z => (evCode (e := x.a ++ z.a) (s := 2 ^ 18)).tag 1 fun _ p => ⟨rfl, p⟩
        · exact fun _ => exPure evNone
      · exact fun _ => exPure evNone
    · norm_num only [wd_eq, size_lit, moved, if_false, Nat.size_one]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem audit_made : Made (2 ^ 14) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ B (l : Link G) b w, vaultCall β (.audit l b) w →
    Cost.Ex E δ (lowPort G β φ B ideal) w (Vault.answer ideal (.audit l b)) (sized (2 ^ 18)) c (69100000000 + 192 * π + 64 * φ.show) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ B l b w hw => ?_, ?_⟩
  · obtain ⟨_, _, _, _, s, _, e, -, -, -, -, hs, -⟩ := hw.2.2
    have ha := hw.2.1
    have := noPair_made.spec E
    have : Has (link β) l w.snd.fst := ⟨ha⟩
    have : Has (table (maybe (pairs 70))) b.seeds s := ⟨hs.1⟩
    have K := exSeeds k ideal (E := E) (δ := δ) (φ := φ) (B := B) (v := pair w.snd.fst s) (l := l) (cs := l.audited.sort (· ≤ ·))
      (d := fun c => (b.seeds c).getD 0) Ev.want ((Ev.want (e := l.audited) (r := picked)).as fun _ p => p.1 ▸ (many_code fun x hx =>
        ⟨rfl, by have := p.2 (by simpa using hx); simp at this; omega⟩).le (by simpa using Finset.card_le_card p.2))
      ((evDiths fun i _ => Ev.want).as fun _ p _ => p)
    refine (K.after (c' := .comp (.pair .fst (.comp (placeCode 4) .snd)) .snd) (k := 15) ?_).mono (fun _ _ => sized_le (by norm_num)) ?_
    · simp only [run, run_place]
      change Prog.ret (pair _ (place 4 w.snd.snd), _) = _
      rw [show w.snd.snd = _ from e]; rfl
    · norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Safe
