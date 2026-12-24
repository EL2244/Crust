import Signer.WrapFacts
import Signer.WrapIdeal
/-! A signing call on a fixed table: the specification, and the signer over the service. -/
namespace MlDsa.Signer.Sd
open Skel Skel.Q Skel.Dist Classical Spec
open Problems (Y Env Key Rho Mat bytesOf rhoBytes tOf)
open Quant (pvia_bind)

section runTo
variable {α β : Type}
def runTo (stops : α → Bool) (f : Nat → α) : Nat → Nat → List α
  | 0, _ => []
  | n + 1, κ => if stops (f κ) then [f κ] else f κ :: runTo stops f n (κ + 7)
theorem mem_runTo {stops : α → Bool} {f : Nat → α} {a : α} : ∀ {n κ}, a ∈ runTo stops f n κ →
    (∃ j, a = f j) ∧ (stops a = true → (runTo stops f n κ).getLast? = some a)
  | 0, _, h => nomatch h
  | n + 1, κ, h => by
    unfold runTo at h ⊢
    split
    · next c =>
      rw [if_pos c, List.mem_singleton] at h
      exact ⟨⟨_, h⟩, fun _ => by rw [h]; rfl⟩
    · next c =>
      rw [if_neg c] at h
      rcases List.mem_cons.1 h with e | e
      · exact ⟨⟨_, e⟩, fun x => absurd (e ▸ x) c⟩
      · refine ⟨(mem_runTo e).1, fun x => ?_⟩
        have := (mem_runTo e).2 x
        rw [List.getLast?_cons, this]; rfl
/-- Lists of attempts that show the same. -/
def Alike (l l' : List Pass) : Prop :=
  (∀ quick, l.flatMap (·.shows quick) = l'.flatMap (·.shows quick)) ∧ l.getLast?.map (·.sig) = l'.getLast?.map (·.sig)
theorem Alike.events {l l' : List Pass} (h : Alike l l') (quick : Bool) : events quick l = events quick l' := by
  have e : ∀ o : Option Pass, o.elim [] (·.sig) = (o.map (·.sig)).getD [] := fun o => by cases o <;> rfl
  unfold Spec.events
  rw [h.1, e, e, h.2]
theorem Alike.cons {p p' : Pass} (e : PassEq p p') {l l' : List Pass} (h : Alike l l') : Alike (p :: l) (p' :: l') := by
  refine ⟨fun q => by rw [List.flatMap_cons, List.flatMap_cons, e.shows, h.1], ?_⟩
  have := h.2
  rw [List.getLast?_cons, List.getLast?_cons, Option.map_some, Option.map_some]
  cases a : l.getLast? <;> cases b : l'.getLast? <;> rw [a, b] at this
  · exact congrArg some e.sig
  · cases this
  · cases this
  · exact this
theorem upTo_gives {O : XQ → Y} {f : Nat → Orc Pass} {g : α → Pass} {v : Nat → α} (h : ∀ κ, ∃ p, Gives O (f κ) p ∧ PassEq p (g (v κ))) :
    ∀ n κ, ∃ l, Gives O (upTo Pass.stops f n κ) l ∧ Alike l ((runTo (fun a => (g a).stops) v n κ).map g)
  | 0, _ => ⟨[], rfl, fun _ => rfl, rfl⟩
  | n + 1, κ => by
    obtain ⟨p, hp, e⟩ := h κ
    obtain ⟨l, hl, a⟩ := upTo_gives h n (κ + 7)
    unfold upTo runTo
    by_cases c : p.stops = true
    · refine ⟨[p], hp.bind (by rw [if_pos c]; rfl), ?_⟩
      rw [if_pos (e.stops ▸ c)]
      exact Alike.cons e ⟨fun _ => rfl, rfl⟩
    · refine ⟨p :: l, hp.bind (by rw [if_neg c]; exact hl.map _), ?_⟩
      rw [if_neg (e.stops ▸ c)]
      exact a.cons e
end runTo

variable (E : Env) (h : XQ → Y) (ρ : Rho) (s : Nat → Int) (K : Bytes)
theorem mskS_noCoin (y : Y) (κ : Nat) : NoCoin (mskS y κ) :=
  NoCoin.bind (NoCoin.bind (Orc.noCoin_mapM (fun _ => Lang.hash_noCoin ..) _) fun _ => trivial) fun _ => trivial
noncomputable def maskAt (y : Y) (κ : Nat) : Nat → Int := choose ((mskS_noCoin y κ).gives h)
theorem maskAt_gives (y : Y) (κ : Nat) : Gives h (mskS y κ) (maskAt h y κ) := choose_spec ((mskS_noCoin y κ).gives h)
noncomputable def viewAt (μ seed : Y) (κ : Nat) : View :=
  realView (E.xa ρ) E.chal s { μ := bytesOf μ } (maskAt h seed κ)
    (h (hpt (bytesOf μ ++ high (commitment (E.xa ρ) { μ := bytesOf μ } (maskAt h seed κ)))))
/-- The attempts of the call on (rnd, μ), and its signature. -/
noncomputable def viewsAt (p : Nm) : List View :=
  runTo (fun v => (passOf E (keyAt E ρ s) v).stops) (viewAt E h ρ s p.2 (h (hpt (K ++ p.enc)))) 1024 0
noncomputable def sigAt (p : Nm) : Bytes := ((viewsAt E h ρ s K p).map (passOf E (keyAt E ρ s))).getLast?.elim [] (·.sig)

theorem gives_via {Q A τ α β : Type} {f : τ → Q → Orc (A × τ)} {T : Prog Q A α} {k : α → Prog Q A β} {t : τ} {x y}
    (a : Gives h (T.via f t) x) (b : Gives h ((k x.1).via f x.2) y) : Gives h ((T.bind k).via f t) y := by
  rw [pvia_bind]; exact a.bind b
theorem loop_gen {P α β : Type} (pre : Nat → P → Orc β) (msk) (F : Prog (MQ P) MA α) (v : Nat → α) (u : List P) (b : β)
    (hF : ∀ κ, κ < 7168 → Gives h (F.via (svc pre msk) ⟨u, some b, κ⟩) (v κ, ⟨u, some b, κ + 7⟩)) (stops : α → Bool) :
    ∀ n κ, κ + 7 * n ≤ 7168 → ∃ j, Gives h ((upTo stops (fun _ => F) n κ).via (svc pre msk) ⟨u, some b, κ⟩)
      (runTo stops v n κ, ⟨u, some b, j⟩)
  | 0, κ, _ => ⟨κ, rfl⟩
  | n + 1, κ, hκ => by
    have a := hF κ (by omega)
    obtain ⟨j, c⟩ := loop_gen pre msk F v u b hF stops n (κ + 7) (by omega)
    unfold upTo runTo
    by_cases x : stops (v κ) = true
    · exact ⟨κ + 7, gives_via h a (by rw [if_pos x, if_pos x]; rfl)⟩
    · refine ⟨j, gives_via h a ?_⟩
      rw [if_neg x, if_neg x, via_map₀]
      exact c.map _
attribute [local irreducible] realView high commitment mskS maskAt in
theorem loop_served (μ seed : Y) (stops : View → Bool) (u : List Nm) : ∀ n κ, κ + 7 * n ≤ 7168 → ∃ j,
    Gives h ((upTo stops (fun _ => upPass (E.xa ρ) E.chal s { μ := bytesOf μ }) n κ).via (svc (preK Nm.enc K) mskS) ⟨u, some seed, κ⟩)
      (runTo stops (viewAt E h ρ s μ seed) n κ, ⟨u, some seed, j⟩) :=
  loop_gen h _ _ _ _ u seed (fun κ hκ => by
    simp only [upPass, Prog.via, svc, if_pos hκ]
    exact ((maskAt_gives h seed κ).map _).bind (Eq.refl _)) stops

attribute [local irreducible] upTo runTo
variable {E h ρ s K} {O : XQ → Y} {tr : Y}
theorem signMu_eq (quick : Bool) (sk μ rnd : Bytes) : signMu quick sk μ rnd = (Fips.expandA (sk.take 32)).bind fun A =>
    if Short A then .ret [.reveal (sk.take 32), .reply [] []] else (hash .shake256 ((sk.drop 32).take 32 ++ rnd ++ μ) 64).bind fun ρ =>
      (upTo Pass.stops (pass (Fips.matrix A) (unpacked 3 2 sk 128) (unpacked 13 4096 sk 1568) μ ρ) 1024 0).bind fun l =>
        .ret (.reveal (sk.take 32) :: events quick l) := rfl
theorem length_bytes (y : Y) (x : Bytes) (hx : x ≠ []) : (bytesOf y ++ x).length ≠ 64 := by
  have := List.length_pos_iff.2 hx
  rw [List.length_append, Problems.PF.bytesOf_length]; omega
attribute [local irreducible] realView high commitment mskS maskAt pass passOf skAt unpacked in
theorem pass_at (T : Tab E O h) (hs : Problems.Short s) (hK : K.length = 32) (μ seed : Y) (κ : Nat) :
    ∃ p, Gives O (pass (E.xa ρ) (unpacked 3 2 (skAt E ρ s K tr) 128) (unpacked 13 4096 (skAt E ρ s K tr) 1568) (bytesOf μ) (bytesOf seed) κ) p ∧
      PassEq p (passOf E (keyAt E ρ s) (viewAt E h ρ s μ seed κ)) := by
  unfold viewAt
  exact pass_gives T hs hK μ seed κ (maskAt_gives h seed κ)
theorem seed_point (T : Tab E O h) (hK : K.length = 32) (rnd : Seed) (μ : Y) :
    O (.shake256, K ++ bytesOf rnd ++ bytesOf μ, 0) = h (hpt (K ++ Nm.enc (rnd, μ))) := by
  rw [T.H _ _ (by simp only [List.length_append, hK, Problems.PF.bytesOf_length]; decide), List.append_assoc]; rfl
attribute [local irreducible] pass passOf viewAt skAt events Fips.expandA hash in
theorem signMu_gives (T : Tab E O h) (hs : Problems.Short s) (hK : K.length = 32) (quick : Bool) (rnd : Seed) (μ : Y) :
    Gives O (signMu quick (skAt E ρ s K tr) (bytesOf μ) (bytesOf rnd))
      (.reveal (rhoBytes ρ) :: events quick ((viewsAt E h ρ s K (rnd, μ)).map (passOf E (keyAt E ρ s)))) := by
  obtain ⟨a, b, -⟩ := sk_parts (E := E) (ρ := ρ) (s := s) (tr := tr) hK
  obtain ⟨l, hl, e⟩ := upTo_gives (O := O) (g := passOf E (keyAt E ρ s)) (v := viewAt E h ρ s μ (h (hpt (K ++ Nm.enc (rnd, μ)))))
    (pass_at (tr := tr) T hs hK μ _) 1024 0
  have e' : events quick ((viewsAt E h ρ s K (rnd, μ)).map (passOf E (keyAt E ρ s))) = events quick l := (e.events quick).symm
  rw [signMu_eq, a, b, e']
  refine Gives.bind (T.xa ρ) ?_
  rw [if_neg (not_short _), T.mat]
  refine Gives.bind (Orc.gives_64 O _) ?_
  rw [seed_point T hK]
  exact Gives.bind hl (Eq.refl _)
/-- The μ of a call. -/
noncomputable def muOf (h : XQ → Y) (tr : Y) (ext : Bool) (m : Bytes) : Bytes := if ext then m else bytesOf (h (hpt (bytesOf tr ++ m)))
attribute [local irreducible] signMu skAt viewsAt events passOf hash in
theorem sign_gives (T : Tab E O h) (hs : Problems.Short s) (hK : K.length = 32) (quick ext : Bool) (rnd : Seed) (m : Bytes) (μ : Y)
    (e : muOf h tr ext m = bytesOf μ) (hm : ext = false → m ≠ []) : Gives O (sign quick ext (skAt E ρ s K tr) m (bytesOf rnd))
      (.reveal (rhoBytes ρ) :: events quick ((viewsAt E h ρ s K (rnd, μ)).map (passOf E (keyAt E ρ s)))) := by
  have := signMu_gives (ρ := ρ) (tr := tr) T hs hK quick rnd μ
  unfold sign
  cases ext with
  | true =>
    obtain rfl : m = bytesOf μ := e
    rw [if_pos rfl, if_pos (Problems.PF.bytesOf_length μ)]
    exact this
  | false =>
    rw [if_neg Bool.false_ne_true, if_neg (hm rfl), (sk_parts hK).2.2]
    refine (Orc.gives_64 O _).bind ?_
    rw [T.H _ _ (length_bytes _ _ (hm rfl))]
    exact (show bytesOf μ = bytesOf (h (.shake256, bytesOf tr ++ m, 0)) from e.symm) ▸ this
theorem reply_reveals (l : List (List Nat)) (l' : Events) : reply (l.map .reveal ++ l') = reply l' := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih
theorem shows_reveals (p : Pass) (quick : Bool) : ∃ l : List (List Nat), p.shows quick = l.map .reveal := by
  cases quick <;> simp only [Pass.shows, Pass.rest, Pass.bit]
  · split
    · exact ⟨[_, _, _, _], rfl⟩
    · exact ⟨[_], rfl⟩
  · split
    · exact ⟨[_], rfl⟩
    · split
      · exact ⟨[_, _], rfl⟩
      · split
        · exact ⟨[_, _, _], rfl⟩
        · split
          · exact ⟨[_, _, _, _], rfl⟩
          · exact ⟨[_, _, _, _, _, _], rfl⟩
theorem reply_events (x : List Nat) (quick : Bool) (l : List Pass) :
    (reply (.reveal x :: events quick l)).1 = l.getLast?.elim [] (·.sig) := by
  have : ∃ r : List (List Nat), l.flatMap (·.shows quick) = r.map .reveal := by
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons p l ih =>
      obtain ⟨a, ha⟩ := shows_reveals p quick
      obtain ⟨b, hb⟩ := ih
      exact ⟨a ++ b, by rw [List.flatMap_cons, ha, hb, List.map_append]⟩
  obtain ⟨r, e⟩ := this
  show (reply (events quick l)).1 = _
  unfold events
  rw [e, reply_reveals]; rfl
end MlDsa.Signer.Sd
