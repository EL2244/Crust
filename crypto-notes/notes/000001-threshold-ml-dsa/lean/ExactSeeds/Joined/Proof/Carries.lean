import ExactSeeds.Joined.Proof.CarriesWhole
import ExactSeeds.Joined.Proof.CarriesReal
import ExactSeeds.Joined.Proof.CarriesTakes
import ExactSeeds.Joined.Proof.CarriesValues
import ExactSeeds.Joined.Proof.CarriesPage
import ExactSeeds.Joined.Proof.CarriesRunTied
import ExactSeeds.Joined.Proof.CarriesRunFirst
import ExactSeeds.Joined.Proof.CarriesRunShapes
import ExactSeeds.Joined.Proof.CarriesRunSecond
import ExactSeeds.Joined.Proof.Signs
/-! # Honest parties sign on a carried part -/
namespace ExactSeeds.Joined.Proof
open Carry

theorem signsCarried : SignsCarried :=
  signsCarried_of toWatched clashRare guessRare noMiss playCounts relabel steps stays (runs_of steps stays starts) pageLaw realCarried
    opens ties (runFirst_of steps stays responseTrue) (runSecond_of steps stays responseTrue) Carry.takes shapes pageLater outputs
end ExactSeeds.Joined.Proof
